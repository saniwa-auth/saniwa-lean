import Saniwa.ToCore.Forms
import Saniwa.ToCore.Requires
open Lean Elab Command

namespace Saniwa.ToCore

open Saniwa.Env

def trName (ctx : Ctx) (want : Option Ty) (x : Ident) : M Core.Expr := do
  let env ← getEnv
  let parts := x.getId.components.map (·.toString (escape := false))
  let head :: rest := parts | throwErrorAt x "missing name"
  let declared : Option Core.Expr :=
    if rest.isEmpty then none
    else (valueOf env head).map fun v => .const { ty := v.ty, ref := x } head
  if let some start := lookupName env ctx x head <|> declared then
    let mut e := start
    for f in rest do
      let found : Option Ty := match e.ty with
        | .named n => (recordFields env n).bind (fieldTy · f)
        | _ => none
      match found with
      | some ty => e := .field { ty, ref := x } e f
      | none =>
        complain x s!"{Core.showTy e.ty} has no field {f}"
        e := .raw { ty := e.ty, ref := x } f (some e)
    expect x want e.ty
    return e
  if rest.isEmpty then
    let found := constantOf env want head
    -- A state variable with this name, declared later, would change the meaning of the claim.
    if ctx.caps.claim && (found matches some (.ctor ..) | some (.extern ..)) then
      modify fun s => { s with constants := head :: s.constants }
    match found with
    | some (.ctor n payload) =>
      if payload.isSome then complain x s!"{head} needs a value. Write {head}(...)"
      return .ctor { ty := .named n, ref := x } n head none
    | some (.bool value) =>
      expect x want .bool
      return .bool { ty := .bool, ref := x } value
    | some .nothing =>
      let some (.option i) := want | throwErrorAt x "cannot determine the type of None"
      return .none { ty := .option i, ref := x }
    | some (.extern t) =>
      expect x want t
      return .extern { ty := t, ref := x } head #[]
    | some (.value t) =>
      expect x want t
      return .const { ty := t, ref := x } head
    | none => pure ()
  awaitValue x head
  if ctx.caps.closed && (stateTy env head).isSome then
    throwErrorAt x s!"a value cannot read the state variable {head}"
  requireSound x head
  match want with
  | some (.named n) =>
    if (ctorsOf env n).isSome then complain x s!"{n} has no value {head}"
    else complain x s!"undefined name: {x.getId}"
  | _ => complain x s!"undefined name: {x.getId}"
  return .raw { ty := want.getD .bool, ref := x } head none

def trFailure (errTy : Ty) (v : Ident) : M Core.Expr := do
  let env ← getEnv
  let .named n := errTy | throwErrorAt v "the failure type must be an enumerated type"
  let cs := (ctorsOf env n).getD []
  let name := nameOf v
  match cs.find? (·.1 == name) with
  | some (_, none) => return .ctor { ty := errTy, ref := v } n name none
  | _ =>
    complain v
      s!"{n} has no failure value {name}. The allowed values are {", ".intercalate (cs.map (·.1))}"
    return .raw { ty := errTy, ref := mkIdent (modelName n ++ Name.mkSimple name) } name none

mutual

partial def tr (ctx : Ctx) (want : Option Ty) (stx : TSyntax `sx) : M Core.Expr :=
  surveyed (do
      surveyParts (fun part => discard <| tr ctx none part) stx
      return .raw { ty := want.getD .bool, ref := stx } "" none) <|
    trExpr ctx want stx

partial def trExpr (ctx : Ctx) (want : Option Ty) (stx : TSyntax `sx) : M Core.Expr :=
  withRef stx do
  let env ← getEnv
  match stx with
  | `(sx| ($e)) => return (← tr ctx want e).parenthesized stx
  | `(sx| $f:ident($as,*)) => trCall f as.getElems
  | `(sx| $m:ident[$k]) =>
    let m ← trName ctx none m
    let .map kt vt := m.ty
      | throwErrorAt stx s!"\"[...]\" applies to a Map, but this expression is {Core.showTy m.ty}"
    let k ← tr ctx (some kt) k
    expect stx want vt
    return .mapGet { ty := vt, ref := stx } m k
  | `(sx| $x:ident) => trName ctx want x
  | `(sx| not $a) =>
    let a ← tr ctx (some .bool) a
    expect stx want .bool
    return .not { ty := .bool, ref := stx } a
  | `(sx| $a and $b) =>
    let (a, b) ← boolOperands a b
    return .and { ty := .bool, ref := stx } a b
  | `(sx| $a implies $b) =>
    let (a, b) ← boolOperands a b
    return .implies { ty := .bool, ref := stx } a b
  | `(sx| $a = $b) =>
    let (a, b) ← trSides (tr ctx) a b
    expect stx want .bool
    return .eq { ty := .bool, ref := stx } a b
  | `(sx| $a < $b) =>
    let a ← tr ctx (some .int) a
    let b ← tr ctx (some .int) b
    expect stx want .bool
    return .lt { ty := .bool, ref := stx } a b
  | `(sx| $a <= $b) =>
    let (a, b) ← intOperands a b
    return .le { ty := .bool, ref := stx } a b
  | `(sx| $a > $b) =>
    let (a, b) ← intOperands a b
    return .gt { ty := .bool, ref := stx } a b
  | `(sx| $a >= $b) =>
    let (a, b) ← intOperands a b
    return .ge { ty := .bool, ref := stx } a b
  | `(sx| $a or $b) =>
    let (a, b) ← boolOperands a b
    return .or { ty := .bool, ref := stx } a b
  | `(sx| $a in $s) => membership a s false
  | `(sx| $a not in $s) => membership a s true
  | `(sx| $a + $b) =>
    let a ← tr ctx (some .int) a
    let b ← tr ctx none b
    let isDuration := b.ty == .named "Duration"
    unless isDuration do expect stx.raw[2] (some .int) b.ty
    expect stx want .int
    return .add { ty := .int, ref := stx } a b isDuration
  | `(sx| $a is $c:ident($v:ident) where $body) =>
    trIs (tr ctx) ctx.caps (fun bound body => tr (ctx.bind bound) (some .bool) body)
      want stx.raw a c v body
  | `(sx| ok $v) =>
    let some (.result o e) := want | throwErrorAt stx "\"ok\" is not allowed here"
    let v ← tr ctx (some o) v
    return .ok { ty := .result o e, ref := stx } v
  | `(sx| error $v:ident) =>
    let some (.result o e) := want | throwErrorAt stx "\"error\" is not allowed here"
    let f ← trFailure e v
    return .error { ty := .result o e, ref := stx } f
  | _ =>
    let raw := stx.raw
    if raw.getKind == ``sxText then trText raw
    else if raw.getKind == ``sxNum then
      expect raw want .int
      return .int { ty := .int, ref := raw } (← natLit raw)
    else if raw.getKind == ``sxMarked then
      let body ← tr ctx want ⟨raw[1]⟩
      return .marked { ty := body.ty, ref := raw, outer := body.info.outer } (idText raw[2][1]) body
    else if raw.getKind == ``sxSet then trSetLit (tr ctx) want raw
    else if raw.getKind == ``sxMap then trMapLit (tr ctx) want raw
    else if raw.getKind == ``sxProj then trProj raw
    else if raw.getKind == ``sxWith then trWith raw
    else if raw.getNumArgs == 4 && atomText raw[1] == "{" then trRecord raw
    else if raw.getKind == ``sxForAll then
      expect raw want .bool
      trQuant "for all" .forAll ctx raw raw[2].getSepArgs.toList raw[4]
    else if raw.getKind == ``sxForSome then
      expect raw want .bool
      trQuant "for some" .forSome ctx raw raw[2].getSepArgs.toList raw[4]
    else if atomText raw[0] == "if" then trIf raw
    else throwErrorAt stx "this form of expression is not allowed here"
where
  boolOperands (a b : TSyntax `sx) : M (Core.Expr × Core.Expr) := do
    let a ← tr ctx (some .bool) a
    let b ← tr ctx (some .bool) b
    expect stx want .bool
    return (a, b)
  intOperands (a b : TSyntax `sx) : M (Core.Expr × Core.Expr) := do
    let a ← tr ctx (some .int) a
    let b ← tr ctx (some .int) b
    expect stx want .bool
    return (a, b)
  membership (a s : TSyntax `sx) (negated : Bool) : M Core.Expr := do
    let s ← if isSetLiteral s.raw then
        tr ctx (some (.set (← tr ctx none a).ty)) s
      else tr ctx none s
    let (elem, set) ← match s.ty with
      | .set e => pure (e, s)
      | .map k _ => pure (k, Core.Expr.mapKeys { ty := .set k, ref := stx } s)
      | t => throwError
          "the right side of \"in\" must be a Set or a Map, but this expression is {Core.showTy t}"
    let a ← tr ctx (some elem) a
    expect stx want .bool
    let found := Core.Expr.contains { ty := .bool, ref := stx } set a
    if negated then return .not { ty := .bool, ref := stx } found
    return found
  trText (raw : Syntax) : M Core.Expr := do
    let env ← getEnv
    let some value := raw[0].isStrLit? | throwErrorAt raw "invalid string literal"
    let some needed := want
      | throwErrorAt raw "cannot determine the type of this string. Use a string where an identifier or text type is expected"
    let found : Option Core.TypeDecl := match needed with
      | .named n => typeDeclOf env n
      | _ => none
    let some decl := found
      | throwErrorAt raw s!"a string is a value of a declared identifier or text type, but this position needs {Core.showTy needed}"
    match decl.shape with
    | .identifier => pure ()
    | .text charset length uri =>
      unless value.isEmpty do
        if let some c := charset then
          unless Text.inCharset charset value do
            throwErrorAt raw s!"{value.quote} has a character outside the charset {c.name} of {decl.name}"
        if let some (min, max) := length then
          unless Text.inLength length value do
            throwErrorAt raw s!"{value.quote} has {value.length} characters, but {decl.name} needs {min}..{max}"
        if uri && !Text.isUri value then
          throwErrorAt raw s!"{value.quote} is not a URI, but {decl.name} needs a URI"
    | _ =>
      throwErrorAt raw s!"a string is a value of a declared identifier or text type, but this position needs {Core.showTy needed}"
    return .text { ty := needed, ref := raw } value
  trProj (raw : Syntax) : M Core.Expr := do
    let env ← getEnv
    let target ← tr ctx none ⟨raw[0]⟩
    let f := nameOf raw[2]
    let found : Option Ty := match target.ty with
      | .named n => (recordFields env n).bind (fieldTy · f)
      | _ => none
    let some ft := found | throwErrorAt raw[2] s!"{Core.showTy target.ty} has no field {f}"
    expect raw want ft
    return .field { ty := ft, ref := raw } target f
  trWith (raw : Syntax) : M Core.Expr := do
    let env ← getEnv
    let t ← tr ctx want ⟨raw[0]⟩
    let .named n := t.ty | throwErrorAt raw[0] "\"with\" applies to a record value"
    if (eventOf env n).isSome then
      throwErrorAt raw[0] s!"{n} is an event that already happened, so it cannot be modified"
    let f := raw[2]
    let fname := nameOf f
    let fty := fieldTy ((fieldsOf env n).getD []) fname
    if fty.isNone then complain f s!"{n} has no field {fname}"
    let v ← tr ctx fty ⟨raw[4]⟩
    return .update { ty := t.ty, ref := raw } t fname f v
  trQuant (word : String)
      (quant : Core.Info → Core.Binder → Core.Expr → Core.Expr → Core.Expr)
      (ctx : Ctx) (whole : Syntax) (ranges : List Syntax) (body : Syntax) : M Core.Expr := do
    match ranges with
    | [] => tr ctx (some .bool) ⟨body⟩
    | r :: rest =>
      let s ← tr ctx none ⟨r[2]⟩
      let .set elem := s.ty
        | throwErrorAt r[2]
            s!"the range of \"{word}\" must be a Set, but this expression is {Core.showTy s.ty}"
      let bound ← newBinder ctx.caps r[0] (nameOf r[0]) elem
      let inner ← trQuant word quant (ctx.bind bound) whole rest body
      return quant { ty := .bool, ref := whole } bound s inner
  trIf (raw : Syntax) : M Core.Expr := do
    let c ← tr ctx (some .bool) ⟨raw[1]⟩
    let a ← tr ctx want ⟨raw[4]⟩
    let b ← tr ctx (some a.ty) ⟨raw[6]⟩
    return .ite { ty := a.ty, ref := raw } c (markOf raw[2]) a b
  trCall (f : Ident) (args : Array (TSyntax `sx)) : M Core.Expr := do
    let env ← getEnv
    let name := nameOf f
    let info (ty : Ty) : Core.Info := { ty, ref := stx }
    let arity (n : Nat) : M Unit := do
      unless args.size == n do
        throwErrorAt f s!"{name} takes {n} arguments, but {args.size} are given"
    if let some (.named n) := want then
      if let some cs := ctorsOf env n then
        match cs.find? (·.1 == name) with
        | some (_, some payload) =>
          arity 1
          let a ← tr ctx (some payload) args[0]!
          return .ctor (info (.named n)) n name (some a)
        | some (_, none) =>
          if builtins.contains name then
            throwErrorAt f s!"case {name} of {n} carries no value, so write {name} without \"(...)\""
        | none => pure ()
    let optionCase := name == "Some" && want matches some (.option _)
    if builtins.contains name && !optionCase && (externOf env name).any (!·.1.isEmpty) then
      throwErrorAt f
        s!"{name} is the name of a provided definition, but the vocabulary also has a function named {name}. Rename the function in the vocabulary"
    if name == "Some" then
      arity 1
      let inner := match want with | some (.option i) => some i | _ => none
      let a ← tr ctx inner args[0]!
      expect f want (.option a.ty)
      return .some (info (.option a.ty)) a
    if name == "Duration" then
      arity 1
      expect f want (.named "Duration")
      return ← trDuration stx args[0]!.raw
    if name == "seconds" then
      arity 1
      let d ← tr ctx (some (.named "Duration")) args[0]!
      expect f want .int
      return .seconds (info .int) d
    if name == "keys" then
      arity 1
      let m ← tr ctx none args[0]!
      let .map k _ := m.ty
        | throwErrorAt f s!"keys applies to a Map, but this expression is {Core.showTy m.ty}"
      expect f want (.set k)
      return .mapKeys (info (.set k)) m
    if name == "happened" then
      arity 1
      let event := args[0]!.raw[0].getId.toString (escape := false)
      requireSealed args[0]!.raw[0] event
      unless ctx.caps.happened.contains event do
        if (historyEvents env).isEmpty then requireHistory f
        throwErrorAt f
          s!"\"happened\" is used only inside an invariant, on an event listed in history: {event}"
      expect f want (.set (.named event))
      return .happened (info (.set (.named event))) event
    if name == "put" then
      arity 3
      let m ← tr ctx want args[0]!
      let .map kt vt := m.ty
        | throwErrorAt f s!"put applies to a Map, but this expression is {Core.showTy m.ty}"
      let k ← tr ctx (some kt) args[1]!
      let v ← tr ctx (some vt) args[2]!
      return .mapPut (info m.ty) m k v
    let (params, ret, isRule, guarded) ← match ruleOf env name with
      | some d => pure (d.paramTys, d.sigTy, true, d.guarded)
      | none => match externalOf env name with
        | some x =>
          if (externOf env name).isSome then
            throwErrorAt f
              s!"{name} is declared with \"external\", but the vocabulary also has a function named {name}. Rename one of them"
          pure (x.paramTys, x.returns, false, false)
        | none => match externOf env name with
          | some (ps, r) => pure (ps, r, false, false)
          | none =>
            awaitCall f name
            throwErrorAt f s!"undefined rule or function: {name}"
    if ctx.caps.closed then
      if (externalOf env name).isSome then
        throwErrorAt f
          s!"a value is fixed, so it cannot use an external function: {name}"
      let reached := ((ruleOf env name).map (·.usesExternals)).getD []
      unless reached.isEmpty do
        throwErrorAt f
          s!"a value is fixed, so it cannot use an external function: {name} uses {", ".intercalate reached}"
    unless params.length == args.size do
      complain f s!"{name} takes {params.length} arguments, but {args.size} are given"
    let mut outs : Array Core.Expr := #[]
    for h : i in [0:args.size] do
      outs := outs.push (← tr ctx params[i]? args[i]!)
    expect f want ret
    if guarded && ctx.caps.closed then
      throwErrorAt f s!"{name} has conditions on its parameters, so it cannot be called inside a value"
    if guarded && !ctx.caps.guardedCalls then
      throwErrorAt f
        s!"{name} has conditions on its parameters, so it cannot yet be called inside an action, an invariant, or a claim"
    if isRule then return .call (info ret) name outs
    return .extern (info ret) name outs
  trRecord (raw : Syntax) : M Core.Expr := do
    let env ← getEnv
    let head : Ident := ⟨raw[0]⟩
    let name := nameOf head
    requireSealed head name
    if let some e := eventOf env name then
      unless ctx.caps.makes == some e.maker do
        throwErrorAt head
          s!"only {e.maker} can create {name}. Take the result of {e.maker} and pass it in"
    if (typeDeclOf env name).any (fun t => !(t.shape matches .record ..)) then
      throwErrorAt head s!"{name} is not a record type"
    if (recordFields env name).isNone then
      awaitType head name
      requireSound head name
    let some fields := recordFields env name
      | throwErrorAt head s!"undefined record type: {name}"
    expect head want (.named name)
    let mut seen : List String := []
    let mut values : Array (String × Syntax × Core.Expr) := #[]
    for fs in raw[2].getArgs do
      let fid : Ident := ⟨fs[0]⟩
      let fname := nameOf fid
      let fty := fieldTy fields fname
      if fty.isNone then complain fid s!"{name} has no field {fname}"
      if seen.contains fname then complain fid s!"duplicate field {fname}"
      let v ← tr ctx fty ⟨fs[2]⟩
      seen := fname :: seen
      values := values.push (fname, fid.raw, v)
    let missing := (fields.map (·.1)).filter (!seen.contains ·)
    unless missing.isEmpty do
      complain head s!"{name} is missing fields: {", ".intercalate missing}"
    return .record { ty := .named name, ref := raw } name values

end

def tyOfName (i : Syntax) : M Ty := do
  let env ← getEnv
  match nameOf i with
  | "Int" => return .int
  | "Bool" => return .bool
  | n =>
    requireSealed i n
    if (recordFields env n).isSome || (ctorsOf env n).isSome then return .named n
    awaitType i n
    requireSound i n
    if ← surveying then return .named n
    throwErrorAt i s!"undefined type: {n}"

partial def tyOf (stx : Syntax) : M Ty := do
  match atomText stx[0] with
  | "Option" => return .option (← tyOf stx[1])
  | "Set" => return .set (← tyOf stx[1])
  | "Map" => return .map (← tyOf stx[1]) (← tyOf stx[2])
  | "(" => tyOf stx[1]
  | _ => tyOfName stx[0]

partial def guardProp (ctx : Ctx) (stx : TSyntax `sx) : M Core.Prop' := withRef stx do
  match stx with
  | `(sx| ($e)) => guardProp ctx e
  | `(sx| not $a) => return .not stx (← guardProp ctx a)
  | `(sx| $a and $b) => return .and stx (← guardProp ctx a) (← guardProp ctx b)
  | `(sx| $a or $b) => return .or stx (← guardProp ctx a) (← guardProp ctx b)
  | `(sx| $a <= $b) =>
    let a ← tr ctx (some .int) a
    let b ← tr ctx (some .int) b
    return .le stx a b
  | `(sx| $a > $b) =>
    let a ← tr ctx (some .int) a
    let b ← tr ctx (some .int) b
    return .gt stx a b
  | `(sx| $a >= $b) =>
    let a ← tr ctx (some .int) a
    let b ← tr ctx (some .int) b
    return .ge stx a b
  | `(sx| $a = $b) =>
    let (a, b) ← trSides (tr ctx) a b
    return .eq stx a b
  | `(sx| $a < $b) =>
    let a ← tr ctx (some .int) a
    let b ← tr ctx (some .int) b
    return .lt stx a b
  | _ => return .holds stx (← tr ctx (some .bool) stx)

end Saniwa.ToCore
