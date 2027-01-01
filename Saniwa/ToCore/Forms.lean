import Saniwa.ToCore.Context
open Lean Elab Command

namespace Saniwa.ToCore

open Saniwa.Env

abbrev Translate := Option Ty → TSyntax `sx → M Core.Expr

def largestInt : Nat := 9007199254740991

def natLit (stx : Syntax) : M Nat := do
  let some n := stx[0].isNatLit? | throwErrorAt stx "write a whole number in digits"
  unless n ≤ largestInt do
    throwErrorAt stx s!"the number {n} is too large. The largest number is {largestInt}"
  return n

partial def isSetLiteral (stx : Syntax) : Bool :=
  stx.getKind == ``sxSet ||
    ((stx.getKind == ``sxMarked || (stx.getNumArgs == 3 && atomText stx[0] == "(")) &&
      isSetLiteral stx[1])

partial def isTextLiteral (stx : Syntax) : Bool :=
  stx.getKind == ``sxText ||
    ((stx.getKind == ``sxMarked || (stx.getNumArgs == 3 && atomText stx[0] == "(")) &&
      isTextLiteral stx[1])

def trSides (tr : Translate) (a b : TSyntax `sx) : M (Core.Expr × Core.Expr) := do
  if isTextLiteral a.raw && !isTextLiteral b.raw then
    let right ← tr none b
    return (← tr (some right.ty) a, right)
  let left ← tr none a
  return (left, ← tr (some left.ty) b)

private def label : Core.Expr → String
  | .var _ b => s!"var {b.id}"
  | .state _ n => s!"state {n}"
  | .happened _ e => s!"happened {e}"
  | .extern _ n _ => s!"extern {n}"
  | .call _ n _ => s!"call {n}"
  | .bool _ v => s!"bool {v}"
  | .text _ v => s!"text {v.quote}"
  | .const _ n => s!"const {n}"
  | .int _ v => s!"int {v}"
  | .durationLit _ v => s!"duration {v}"
  | .none _ => "none"
  | .some .. => "some"
  | .ctor _ t n _ => s!"ctor {t}.{n}"
  | .record _ t fs => s!"record {t} {fs.map (·.1)}"
  | .update _ _ f _ _ => s!"update {f}"
  | .field _ _ n => s!"field {n}"
  | .mapGet .. => "mapGet"
  | .mapPut .. => "mapPut"
  | .mapKeys .. => "mapKeys"
  | .contains .. => "contains"
  | .not .. => "not"
  | .and .. => "and"
  | .or .. => "or"
  | .implies .. => "implies"
  | .eq .. => "eq"
  | .lt .. => "lt"
  | .le .. => "le"
  | .gt .. => "gt"
  | .ge .. => "ge"
  | .add .. => "add"
  | .seconds .. => "seconds"
  | .forAll _ b _ _ => s!"forAll {b.id}"
  | .forSome _ b _ _ => s!"forSome {b.id}"
  | .isSome _ _ b _ => s!"isSome {b.id}"
  | .isCase _ _ c _ b _ => s!"isCase {c} {b.id}"
  | .ite .. => "ite"
  | .ok .. => "ok"
  | .error .. => "error"
  | .raw _ n _ => s!"raw {n}"
  | .setLit .. => "setLit"
  | .mapLit .. => "mapLit"
  | .marked .. => "marked"

private def unmarked : Core.Expr → Core.Expr
  | .marked _ _ body => unmarked body
  | e => e

partial def sameSyntax (a b : Core.Expr) : Bool :=
  let a := unmarked a
  let b := unmarked b
  label a == label b && a.children.size == b.children.size &&
    (a.children.zip b.children).all fun (x, y) => sameSyntax x y

def trSetLit (tr : Translate) (want : Option Ty) (raw : Syntax) : M Core.Expr := do
  let items := raw[1].getSepArgs
  match want with
  | some (.set elem) =>
    let items ← items.mapM fun x => tr (some elem) ⟨x⟩
    return .setLit { ty := .set elem, ref := raw } items
  | some (.map k v) =>
    unless items.isEmpty do
      throwErrorAt raw ("this position needs " ++ Core.showTy (.map k v) ++
        ". Write the entries as {key => value}")
    return .mapLit { ty := .map k v, ref := raw } #[]
  | some t =>
    throwErrorAt raw s!"type mismatch: this position needs {Core.showTy t}, but the expression is a Set"
  | none =>
    throwErrorAt raw "cannot determine the type of \{...}. Use it where a Set or a Map type is expected"

def trMapLit (tr : Translate) (want : Option Ty) (raw : Syntax) : M Core.Expr := do
  let some want := want
    | throwErrorAt raw "cannot determine the type of \{...}. Use it where a Set or a Map type is expected"
  let .map kt vt := want
    | throwErrorAt raw s!"type mismatch: this position needs {Core.showTy want}, but the expression is a Map"
  let mut entries : Array (Core.Expr × Core.Expr) := #[]
  for entry in raw[1].getSepArgs do
    let key ← tr (some kt) ⟨entry[0]⟩
    let value ← tr (some vt) ⟨entry[2]⟩
    if entries.any (sameSyntax ·.1 key) then
      complain entry[0] s!"duplicate key in a Map: {srcText entry[0]}"
    entries := entries.push (key, value)
  return .mapLit { ty := want, ref := raw } entries

def trDuration (ref : Syntax) (arg : Syntax) : M Core.Expr := do
  unless arg.getKind == ``sxNum do
    throwErrorAt arg "Duration(...) takes a whole number written in digits, such as Duration(600)"
  return .durationLit { ty := .named "Duration", ref } (← natLit arg)

def resultCases (ref : Syntax) (ok err : Ty) (written : List String) :
    M (List (String × Option Ty) × Option String) := do
  let env ← getEnv
  let named : Option (String × List (String × Option Ty)) := match err with
    | .named n => (ctorsOf env n).map (n, ·)
    | _ => none
  if let some (n, cs) := named then
    if let some (bad, _) := cs.find? fun c => c.1 == "ok" || c.1 == "error" then
      throwErrorAt ref
        s!"{Core.showTy (.result ok err)} cannot be matched on, because {n} has a case named {bad}"
  match named with
  | some (n, c :: cs) =>
    if written.contains "error" then
      if let some (other, _) := (c :: cs).find? (written.contains ·.1) then
        throwErrorAt ref
          s!"\"match\" cannot use both \"error\" and the case {other} of {n}. Use one of the two forms"
      return ([("ok", some ok), ("error", some err)], none)
    return (("ok", some ok) :: c :: cs, some n)
  | _ => return ([("ok", some ok), ("error", some err)], none)

def trIs (tr : Translate) (caps : Caps) (bind : Core.Binder → TSyntax `sx → M Core.Expr)
    (want : Option Ty) (stx : Syntax) (a : TSyntax `sx) (c v : Ident) (body : TSyntax `sx) :
    M Core.Expr := do
  let env ← getEnv
  let a ← tr none a
  let cname := nameOf c
  let union : Option (String × List (String × Option Ty)) := match a.ty with
    | .named n => (ctorsOf env n).map (n, ·)
    | _ => none
  if let some (n, cs) := union then
    let some (_, payload) := cs.find? (·.1 == cname)
      | throwErrorAt c s!"{n} has no case {cname}"
    let some inner := payload
      | throwErrorAt c s!"case {cname} of {n} carries no value, so write = {cname} instead"
    singleValue c n cname
    let bound ← newBinder caps v (nameOf v) inner
    let body ← bind bound body
    expect stx want .bool
    return .isCase { ty := .bool, ref := stx } a cname (cs.map (·.1)) bound body
  unless c.getId == `Some do complain c "write Some(name) after \"is\""
  let inner ← match a.ty with
    | .option i => pure i
    | t =>
      complain stx[0]
        s!"\"is Some(...)\" applies to an Option value, but this expression is {Core.showTy t}"
      pure t
  let bound ← newBinder caps v (nameOf v) inner
  let body ← bind bound body
  expect stx want .bool
  return .isSome { ty := .bool, ref := stx } a bound body

end Saniwa.ToCore
