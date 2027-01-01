import Saniwa.Emit.Context
open Lean Elab Command

namespace Saniwa.Emit

def intLit (value : Nat) : M Term :=
  `(($(Syntax.mkNumLit (toString value)) : $(mkCIdent ``Int)))

def collection (ty : Ty) (value : Term) : M Term := do
  `(($value : $(← (tyTerm (← read).rawFor ty : CommandElabM Term))))

def setLit (ty : Ty) (items : Array Term) : M Term := do
  collection ty (← `($(mkCIdent ``Saniwa.Model.Set.ofList) [$items,*]))

def mapLit (ty : Ty) (entries : Array (Term × Term)) : M Term := do
  let empty ← collection ty (← `($(mkCIdent ``Saniwa.Model.Map.ofList) []))
  entries.foldlM (init := empty) fun map (k, v) =>
    `($(mkCIdent ``Saniwa.Model.Map.put) $map $k $v)

def resultPattern (err : Ty) (ctor : String) (value : Option Term) : M Term := do
  if ctor == "ok" then
    `(Except.ok $(value.getD (← `(_))))
  else if ctor == "error" then
    `(Except.error $(value.getD (← `(_))))
  else
    let .named e := err | throwError "internal error: unknown case shape"
    let head := mkCIdent (Env.modelName e ++ Name.mkSimple ctor)
    match value with
    | some v => `(Except.error ($head:ident $v))
    | none => `(Except.error $head:ident)

end Saniwa.Emit
