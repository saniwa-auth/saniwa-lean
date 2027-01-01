import Saniwa.State
import Saniwa.Grammar
import Saniwa.Vocabulary.Grammar
import Saniwa.Prelude
import Saniwa.Obligation
import Saniwa.Outcome
open Lean Elab Command

register_option saniwa.leanErrorsOnly : Bool := {
  defValue := false
  descr := "skip the type checks of saniwa and observe the errors that Lean reports"
}

namespace Saniwa.Env

def modelName (n : String) : Name := .str `Saniwa.Model n
def subjectName (n : String) : Name := .str `Subject n
def dataName (n : String) : Name := .str (subjectName n) "Data"
def externalClass (n : String) : Name := .str (modelName n) "External"

def builtins : List String := ["Some", "keys", "put", "happened", "Duration", "seconds"]

def srcText (stx : Syntax) : String :=
  let raw := (stx.getSubstring? (withLeading := false) (withTrailing := false)).map (·.toString)
  " ".intercalate ((raw.getD "").splitToList Char.isWhitespace |>.filter (!·.isEmpty))

def atomText (stx : Syntax) : String :=
  match stx with
  | .atom _ v => v.trimAscii.toString
  | .node _ _ args => args.foldl (fun s a => if s.isEmpty then atomText a else s) ""
  | _ => ""

def idText (ruleIdStx : Syntax) : String := ruleIdStx[0].getAtomVal
def nameOf (i : Syntax) : String := i.getId.toString (escape := false)
def markOf (opt : Syntax) : Option String := opt.getOptional?.map (idText ·[1])

def nameIdent (d : Syntax) : Syntax := if d.getKind == ``saniwaAttack then d[2] else d[1]
def declName (d : Syntax) : String := nameOf (nameIdent d)

def leanOnly : CommandElabM Bool :=
  return (← getOptions).getBool `saniwa.leanErrorsOnly false

partial def tyOfExpr : Expr → Option Ty
  | .const ``Int _ => some .int
  | .const ``Bool _ => some .bool
  | .app (.const ``Option _) a => .option <$> tyOfExpr a
  | .app (.const ``Saniwa.Model.Set _) a => .set <$> tyOfExpr a
  | .app (.app (.const ``Saniwa.Model.Map _) k) v => return .map (← tyOfExpr k) (← tyOfExpr v)
  | .app (.app (.const ``Except _) e) a => return .result (← tyOfExpr a) (← tyOfExpr e)
  | .const (.str `Saniwa.Model n) _ => some (.named n)
  | _ => none

def fieldsOf (env : Environment) (n : String) : Option (List (String × Ty)) :=
  if !isStructure env (modelName n) then none else
  some <| (getStructureFields env (modelName n)).toList.filterMap fun f => do
    let info ← env.find? (modelName n ++ f)
    let .forallE _ _ body _ := info.type | none
    return (f.toString (escape := false), ← tyOfExpr body)

def stateFields (env : Environment) : List (String × Ty) := (fieldsOf env "World").getD []

def unsupportedStateField (env : Environment) : Option (String × Lean.Expr) :=
  if !isStructure env (modelName "World") then none else
  (getStructureFields env (modelName "World")).toList.findSome? fun f => do
    let info ← env.find? (modelName "World" ++ f)
    let .forallE _ _ body _ := info.type | none
    if (tyOfExpr body).isSome then none else some (f.toString (escape := false), body)

def ctorsOf (env : Environment) (n : String) : Option (List (String × Option Ty)) := do
  if isStructure env (modelName n) then none
  let some (.inductInfo v) := env.find? (modelName n) | none
  return v.ctors.map fun c =>
    (c.getString!, match env.find? c with
      | some (.ctorInfo i) => match i.type with
        | .forallE _ d _ _ => tyOfExpr d
        | _ => none
      | _ => none)

partial def arrowOf : Expr → Option (List Ty × Ty)
  | .forallE _ d b _ => do
    let (ps, r) ← arrowOf b
    return ((← tyOfExpr d) :: ps, r)
  | e => (([], ·)) <$> tyOfExpr e

def externOf (env : Environment) (n : String) : Option (List Ty × Ty) := do
  let some (.opaqueInfo v) := env.find? (modelName n) | none
  arrowOf v.type

def envConstNames (env : Environment) : Array Name :=
  (env.header.moduleNames.zip env.header.moduleData).foldl (init := #[]) fun found (name, data) =>
    if [`Init, `Std, `Lean, `Lake].contains name.getRoot then found
    else found ++ data.constNames.filter (`Saniwa.Model).isPrefixOf

private def ctorNamed (env : Environment) (c : Name) : Option String :=
  match c with
  | .str _ n =>
    if (`Saniwa.Model).isPrefixOf c && !(modelName "Outcome").isPrefixOf c &&
        (env.find? c matches some (.ctorInfo _)) then some n
    else none
  | _ => none

initialize importedCtorsExt : EnvExtension (Option (Std.HashSet String)) ←
  registerEnvExtension (pure none)

private def importedCtors (env : Environment) : Std.HashSet String :=
  match importedCtorsExt.getState env with
  | some names => names
  | none => .ofList ((envConstNames env).toList.filterMap (ctorNamed env))

def cacheImportedCtors : CommandElabM Unit := do
  let env ← getEnv
  if (importedCtorsExt.getState env).isNone then
    let names := importedCtors env
    modifyEnv fun env => importedCtorsExt.setState env (some names)

def isCtorName (env : Environment) (n : String) : Bool :=
  (importedCtors env).contains n ||
    env.constants.map₂.foldl (fun found c _ => found || ctorNamed env c == some n) false

def coreDecls (env : Environment) : List Core.Decl := (registry env).decls.toList

def register (d : Core.Decl) : CommandElabM Unit :=
  modifyEnv fun env => entryExt.addEntry env (.core d)

def ruleOf (env : Environment) (n : String) : Option Core.RuleDecl := (registry env).rules[n]?

def transitionOf (env : Environment) (n : String) : Option Core.TransitionDecl :=
  (registry env).transitions[n]?

def eventOf (env : Environment) (n : String) : Option EventInfo := (registry env).events[n]?

def eventsMadeBy (env : Environment) (rule : String) : List EventInfo :=
  ((registry env).made.getD rule #[]).toList

def historyEvents (env : Environment) : List String := (registry env).history

def handles (env : Environment) (event : String) : Bool := (registry env).handled.contains event

def groupOf (env : Environment) (n : String) : Option (List String) := (registry env).groups[n]?

def clashes (env : Environment) : List String := (registry env).clashes.toList

def typeDeclOf (env : Environment) (n : String) : Option Core.TypeDecl := (registry env).types[n]?

def valueOf (env : Environment) (n : String) : Option Core.ValueDecl := (registry env).values[n]?

def hasStateBlock (env : Environment) : Bool := (registry env).stateDeclared

def actorOf (env : Environment) (n : String) : Option Core.Actor := (registry env).actors[n]?

def documentOf (env : Environment) (id : String) : Option Core.Document :=
  (registry env).documents[id]?

def requirementOf (env : Environment) (id : String) : Option Core.Requirement :=
  (registry env).requirements[id]?

def designDecisionOf (env : Environment) (id : String) : Option Core.DesignDecision :=
  (registry env).designDecisions[id]?

def requirementMandatory (env : Environment) (id : String) : Option Bool :=
  (requirementOf env id).map <|
    Core.mandatoryThrough (requirementOf env) (registry env).requirements.size

def externalOf (env : Environment) (n : String) : Option Core.ExternalDecl :=
  (registry env).externals[n]?

def historyExternals (env : Environment) : List String := (registry env).historyExternals

def handlerExternals (env : Environment) (event : String) : List String :=
  (registry env).handlerExternals.getD event []

def eventExternals (env : Environment) (event : String) : List String :=
  (((eventOf env event).bind fun e => ruleOf env e.maker).map (·.usesExternals)).getD []

def recordFields (env : Environment) (n : String) : Option (List (String × Ty)) :=
  ((eventOf env n).map (·.fields)) <|> fieldsOf env n

def typeName (env : Environment) (n : String) (rawFor : Option String := none) : Name :=
  match eventOf env n with
  | some e => if rawFor == some e.maker then dataName n else subjectName n
  | none => modelName n

end Saniwa.Env
