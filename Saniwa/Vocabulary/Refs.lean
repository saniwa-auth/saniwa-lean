import Saniwa.Vocabulary.Grammar
open Lean

namespace Saniwa.Refs

structure Ref where
  name : String
  stx : Syntax
  asArgument : Bool := false
  deriving Inhabited

private def text (stx : Syntax) : String :=
  match stx with
  | .atom _ v => v.trimAscii.toString
  | _ => ""

private def nameOf (i : Syntax) : String :=
  ((i.getId.components.head?).map (·.toString (escape := false))).getD ""

private def bound (scope : List String) (i : Syntax) : List String :=
  if i.isIdent then nameOf i :: scope else scope

private def ident (scope : List String) (i : Syntax) (asArgument : Bool := false) : Array Ref :=
  if i.isIdent && !scope.contains (nameOf i) then #[{ name := nameOf i, stx := i, asArgument }]
  else #[]

private def applies (stx : Syntax) (opening : String) : Bool :=
  stx.getNumArgs == 4 && stx[0].isIdent && text stx[1] == opening

private def typeKinds : List SyntaxNodeKind :=
  [``tyNamed, ``tyOption, ``tySet, ``tyMap, ``tyParen]

mutual

partial def expr (scope : List String) (stx : Syntax) : Array Ref :=
  let k := stx.getKind
  if stx.isIdent then ident scope stx
  else if typeKinds.contains k then #[]
  else if applies stx "(" then
    if nameOf stx[0] == "happened" then #[]
    else stx[2].getSepArgs.flatMap (argument scope)
  else if applies stx "{" then stx[2].getArgs.flatMap fun field => expr scope field[2]
  else if applies stx "[" then ident scope stx[0] ++ argument scope stx[2]
  else if k == ``sxForAll || k == ``sxForSome then
    let (found, inner) := stx[2].getSepArgs.foldl (init := (#[], scope)) fun (found, scope) range =>
      (found ++ expr scope range[2], bound scope range[0])
    found ++ expr inner stx[4]
  else if k == ``sxIsSome then expr scope stx[0] ++ expr (bound scope stx[4]) stx[7]
  else if k == ``sxProj then expr scope stx[0]
  else if k == ``sxWith then expr scope stx[0] ++ expr scope stx[4]
  else if stx.getNumArgs == 2 && text stx[0] == "error" then #[]
  else stx.getArgs.flatMap (expr scope)

partial def argument (scope : List String) (stx : Syntax) : Array Ref :=
  if stx.getNumArgs == 1 && stx[0].isIdent && stx[0].getId.components.length == 1 then
    ident scope stx[0] (asArgument := true)
  else expr scope stx

end

private partial def statements (scope : List String) (stmts : Array Syntax) : Array Ref :=
  let step := fun (found, scope) (st : Syntax) =>
    let k := st.getKind
    if k == ``stmtLet then (found ++ expr scope st[3], bound scope st[1])
    else
      let here : Array Ref :=
        if k == ``stmtRequire then expr scope st[1]
        else if k == ``stmtPut then ident scope st[0] ++ expr scope st[2] ++ expr scope st[5]
        else if k == ``stmtAssign then ident scope st[0] ++ expr scope st[2]
        else if k == ``stmtAdd then
          ident scope st[0] ++ expr scope st[2] ++ ((st[3].getArgs[1]?).map (expr scope)).getD #[]
        else if k == ``stmtMatch then
          expr scope st[1] ++ st[2].getArgs.flatMap fun arm =>
            let pattern := arm[0][0]
            let inner := if pattern.getKind == `null then scope else bound scope pattern[1]
            statements inner arm[2].getArgs
        else if k == ``stmtRun then
          st[3].getSepArgs.flatMap (expr scope) ++
            ((st[5].getOptional?).map fun also_ =>
              statements (bound scope also_[2]) also_[5].getArgs).getD #[]
        else if [``stmtDisabled, ``stmtApply, ``stmtHook].contains k then #[]
        else expr scope st
      (found ++ here, scope)
  (stmts.foldl (init := (#[], scope)) step).1

private def body (scope : List String) (stx : Syntax) : Array Ref :=
  if stx.getKind == ``bodySteps then
    (stx[0].getArgs.flatMap fun st =>
      expr scope st[1] ++ ((st[5].getArgs[1]?).map (expr scope)).getD #[]) ++ expr scope stx[2]
  else if stx.getKind == ``bodyMatch then
    expr scope stx[1] ++ stx[2].getArgs.flatMap fun arm =>
      let inner := ((arm[0][1].getArgs[1]?).map (bound scope)).getD scope
      expr inner arm[2]
  else expr scope stx[0]

private def rule (d : Syntax) : Array Ref :=
  let binders := d[2].getArgs
  let scope := binders.foldl (init := []) fun scope b => bound scope b[1]
  (binders.flatMap fun b => expr scope b[4]) ++ body scope d[8]

private def action (d : Syntax) (offset : Nat) : Array Ref :=
  let (found, scope) := d[3 + offset].getArgs.foldl (init := (#[], [])) fun (found, scope) b =>
    (found ++ expr scope b[3], bound scope b[1])
  found ++ statements scope d[4 + offset].getArgs

def of (d : Syntax) : Array Ref :=
  let k := d.getKind
  if k == ``saniwaRule then rule d
  else if k == ``saniwaTransition then
    statements (d[2].getArgs.foldl (init := []) fun scope b => bound scope b[1]) d[3].getArgs
  else if k == ``saniwaAction then action d 0
  else if k == ``saniwaAttack then action d 1
  else if k == ``saniwaInvariant then expr [] d[3]
  else if k == ``saniwaClaim then expr [] d[3] ++ expr [] d[5]
  else if k == ``saniwaOn then
    statements (bound [] d[3]) d[5].getArgs ++
      ((d[6].getArgs[1]?).map fun names => names.getSepArgs.flatMap (ident [])).getD #[]
  else if k == ``saniwaGroup then d[3].getSepArgs.flatMap (ident [])
  else if valueDeclKinds.contains k then expr [] d[5]
  else if k == ``saniwaState then
    let scope := d[1].getArgs.toList.map fun line => nameOf line[0]
    d[1].getArgs.flatMap fun line => ((line[3].getArgs[1]?).map (expr scope)).getD #[]
  else #[]

end Saniwa.Refs
