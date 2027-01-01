import Saniwa.ToCore.Expr
open Lean Elab Command Meta Parser

namespace Saniwa.ToCore

open Saniwa.Env

private def providedTypes : List String := ["World", "Int", "Bool", "Option"]

private def providedValues : List String := ["World", "true", "false", "None"]

private def generatedMembers : List String :=
  ["mk", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx",
    "ctorElim", "ctorElimType", "ofNat", "ofNat_ctorIdx", "below", "brecOn"]

private def memberName (i : Syntax) (what : String) (seen : List String) : M String := do
  let name := nameOf i
  unless i.getId.components.length == 1 do throwErrorAt i "a name cannot contain \".\""
  if name.toList.any Char.isWhitespace then throwErrorAt i s!"a name cannot contain spaces: {name}"
  if seen.contains name then throwErrorAt i s!"duplicate {what}: {name}"
  if name.startsWith "_" || generatedMembers.contains name then
    throwErrorAt i s!"{name} cannot be used as a {what} name, because Lean generates a definition with this name"
  return name

private def hasInstances (name : String) : M Bool :=
  liftM (m := CommandElabM) <| liftTermElabM do
    let ty := mkConst (modelName name)
    let found (cls : Name) : TermElabM Bool := do
      return (← synthInstance? (← mkAppM cls #[ty])).isSome
    return (← found ``Inhabited) && (← found ``DecidableEq)

private def storedTy (stx : Syntax) : M Ty := do
  let ty ← tyOf stx
  let env ← getEnv
  for n in Core.namedIn ty do
    if (eventOf env n).isSome then
      throwErrorAt stx s!"a declared type, value, or state variable cannot contain an event: {n}"
    if n == "World" then throwErrorAt stx "World is the state, so it cannot be used as a type here"
    unless (typeDeclOf env n).isSome do
      unless ← hasInstances n do
        throwErrorAt stx s!"{n} has no Inhabited and DecidableEq instances, so it cannot be used here"
  return ty

private def referableName (i : Syntax) : M Unit := do
  let written := (i.getSubstring? (withLeading := false) (withTrailing := false)).map (·.toString)
  let name := nameOf i
  let reserved := ((getTokenTable (← getEnv)).find? name).isSome
  if reserved && written == some name then
    throwErrorAt i s!"{name} is a reserved word. Write «{name}» to use it as a name"

private def trCondition (acc : Option Text.Charset × Option (Nat × Nat) × Bool) (c : Syntax) :
    M (Option Text.Charset × Option (Nat × Nat) × Bool) := do
  let (charset, length, uri) := acc
  let once (set : Bool) (word : String) : M Unit := do
    if set then throwErrorAt c s!"\"{word}\" appears twice"
  if c.getKind == ``condCharset then
    once charset.isSome "charset"
    let name := nameOf c[1]
    let some found := Text.Charset.all.find? (·.name == name)
      | throwErrorAt c[1]
          s!"unknown charset {name}. The charsets are {", ".intercalate (Text.Charset.all.map (·.name))}"
    return (some found, length, uri)
  else if c.getKind == ``condLength then
    once length.isSome "length"
    let (some min, some max) := (c[1].isNatLit?, c[3].isNatLit?)
      | throwErrorAt c "invalid length"
    unless min ≤ max do
      throwErrorAt c[1] s!"the minimum length {min} exceeds the maximum length {max}"
    return (charset, some (min, max), uri)
  else
    once uri "uri"
    return (charset, length, true)

private def trCases (d : Syntax) (what : String) : M (List (Syntax × String × Array Syntax)) := do
  let name := declName d
  let mut seen : List String := []
  let mut cases : List (Syntax × String × Array Syntax) := []
  for c in d[3].getArgs do
    let case_ ← memberName c[0] "case" seen
    referableName c[0]
    seen := case_ :: seen
    let payload := (c[1].getArgs[1]?).map (·.getSepArgs)
    if payload.any (·.isEmpty) then
      throwErrorAt c[0] s!"write a type inside the parentheses of {case_}, or remove them"
    cases := cases ++ [(c[0], case_, payload.getD #[])]
  if cases.isEmpty then
    throwErrorAt d[1] s!"{what} {name} has no case. Write each case on an indented line"
  return cases

def trTypeDecl (d : Syntax) : M Core.Decl := do
  let name := declName d
  let k := d.getKind
  if providedTypes.contains name then
    throwErrorAt d[1] s!"{name} cannot be used as a type name, because saniwa provides it"
  let basis := markOf d[2]
  let needsBasis (what : String) : M Unit := do
    if basis.isNone then
      throwErrorAt d[1] s!"{what} {name} needs a basis. Write [ID] after the name"
  let shape ← if k == ``saniwaIdentifier then pure Core.TypeShape.identifier
    else if k == ``saniwaText then
      let (charset, length, uri) ← d[3].getArgs.foldlM trCondition (none, none, false)
      if charset.isSome || length.isSome || uri then needsBasis "a text type with conditions such as"
      pure (.text charset length uri)
    else if k == ``saniwaEnum then
      let cases ← trCases d "enum"
      for (ref, case_, payload) in cases do
        unless payload.isEmpty do
          throwErrorAt ref s!"an enum case carries no value: {case_}. Use union for cases with values"
      pure (.enum (cases.map (·.2.1)))
    else if k == ``saniwaUnion then
      let cases ← (← trCases d "union").mapM fun (ref, case_, payload) => do
        if payload.size > 1 then
          throwErrorAt ref s!"case {case_} takes at most one value. Use a record to group values"
        return (case_, ← payload[0]?.mapM storedTy)
      pure (.union cases)
    else if k == ``saniwaRecord then
      let mut fields : List (String × Ty) := []
      for f in d[3].getArgs do
        let field ← memberName f[0] "field" (fields.map (·.1))
        fields := fields ++ [(field, ← storedTy f[2])]
      if fields.isEmpty then
        throwErrorAt d[1] s!"record {name} has no field. Write each field on an indented line"
      pure (.record fields)
    else
      unless name == "Duration" do throwErrorAt d[1] "a duration type must be named Duration"
      needsBasis "the duration type"
      pure .duration
  return .typeDecl { ref := d, name, shape, basis }

def trValue (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  let name := declName d
  let choices := d.getKind == ``saniwaChoices
  if providedValues.contains name then
    throwErrorAt d[1] s!"{name} cannot be used, because it is the name of a provided definition"
  if (stateTy env name).isSome then
    throwErrorAt d[1] s!"the name duplicates a state variable: {name}"
  let basis := markOf d[4]
  if !choices && basis.isNone then
    throwErrorAt d[1] s!"const {name} needs a basis. Write [ID] after the type"
  let ty ← storedTy d[3]
  let value ← tr { caps := .value } (some ty) ⟨d[5]⟩
  return .valueDecl { ref := d, name, ty, value, basis, choices }

def trState (d : Syntax) : M Core.Decl := do
  let env ← getEnv
  if hasStateBlock env then throwErrorAt d[0] "only one state block is allowed"
  if env.contains (modelName "World") then
    throwErrorAt d[0] "World is already defined. A model has either a handwritten World or one state block"
  let mut vars : Array Core.StateVar := #[]
  for line in d[1].getArgs do
    let ref := line[0]
    let name ← memberName ref "state variable" (vars.toList.map (·.name))
    referableName ref
    if name == "initial" then
      throwErrorAt ref "initial cannot be used as a state variable name, because World.initial is the initial state"
    if providedValues.contains name || builtins.contains name then
      throwErrorAt ref s!"{name} cannot be used, because it is the name of a provided definition"
    if (valueOf env name).isSome then throwErrorAt ref s!"duplicate name: {name}"
    let ty ← storedTy line[2]
    let some value := line[3].getArgs[1]?
      | throwErrorAt ref s!"state variable {name} needs an initial value. Write = <value> after the type"
    let initial ← if value.getKind == ``saniwaEmpty then
        unless (ty matches .set .. | .map ..) do
          throwErrorAt value s!"\{} is an empty Set or Map, but {name} is {Core.showTy ty}"
        pure none
      else some <$> tr { caps := .value } (some ty) ⟨value⟩
    vars := vars.push { ref, name, ty, initial }
  if vars.isEmpty then
    throwErrorAt d[0] "a state block needs at least one variable. Write each variable on an indented line"
  return .state d vars

end Saniwa.ToCore
