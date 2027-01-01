import Tests.Library
import Tests.Semantics.Compare
import Tests.Semantics.Scope

load_model "Models/Semantics.lean"

open Lean Tests.Semantics Saniwa.Model Subject

private def program : Program := Program.parse (ir_literal%)

#guard Program.names program.actions ==
  ["bringIn", "reserveCopy", "borrowCopy", "stashCopy", "moveTime", "recoverCopy", "sweepLost",
    "releaseFound", "closeDesk", "welcomeHolder"]

#guard Program.names program.fns ==
  ["copyOnShelf", "copyLoan", "copyReservedElsewhere", "copyLendable", "returnDate", "latest",
    "copyHeldBy", "newLoanRecord", "listedIn", "takesBoth"]

#guard Program.names program.invariants ==
  ["loansMatchShelves", "refusedStayMembers", "holdersAreMembers"]

#eval expectAgreement program "copyOnShelf" copyOnShelf
#eval expectAgreement program "copyLoan" copyLoan
#eval expectAgreement program "copyReservedElsewhere" copyReservedElsewhere
#eval expectAgreement program "copyLendable" copyLendable
#eval expectAgreement program "returnDate" returnDate
#eval expectAgreement program "latest" latest
#eval expectAgreement program "copyHeldBy" copyHeldBy
#eval expectAgreement program "newLoanRecord" newLoanRecord
#eval expectAgreement program "listedIn" listedIn
#eval expectAgreement program "takesBoth" takesBoth

#eval expectAgreement program "bringIn" bringIn
#eval expectAgreement program "reserveCopy" reserveCopy
#eval expectAgreement program "borrowCopy" borrowCopy
#eval expectAgreement program "stashCopy" stashCopy
#eval expectAgreement program "moveTime" moveTime
#eval expectAgreement program "recoverCopy" recoverCopy
#eval expectAgreement program "sweepLost" sweepLost
#eval expectAgreement program "releaseFound" releaseFound
#eval expectAgreement program "closeDesk" closeDesk
#eval expectAgreement program "welcomeHolder" welcomeHolder

#eval expectAgreement program "loansMatchShelves" loansMatchShelves
#eval expectAgreement program "refusedStayMembers" refusedStayMembers
#eval expectAgreement program "holdersAreMembers" holdersAreMembers

#guard exercised program "bringIn" bringIn
#guard exercised program "reserveCopy" reserveCopy
#guard exercised program "borrowCopy" borrowCopy
#guard exercised program "stashCopy" stashCopy
#guard exercised program "moveTime" moveTime
#guard exercised program "recoverCopy" recoverCopy
#guard exercised program "sweepLost" sweepLost
#guard exercised program "releaseFound" releaseFound
#guard exercised program "closeDesk" closeDesk
#guard exercised program "welcomeHolder" welcomeHolder
#guard exercised program "loansMatchShelves" loansMatchShelves
#guard exercised program "refusedStayMembers" refusedStayMembers
#guard exercised program "holdersAreMembers" holdersAreMembers

#guard_msgs in
#check_action_scopes

private partial def rewrite (f : Json → Json) (j : Json) : Json :=
  match f j with
  | .obj kvs => Json.mkObj (kvs.toList.map fun (k, v) => (k, rewrite f v))
  | .arr items => .arr (items.map (rewrite f))
  | other => other

private def has (j : Json) (key value : String) : Bool :=
  (j.getObjValAs? String key).toOption == some value

private def inAction (name : String) (f : Json → Json) : Program :=
  { program with
    actions := program.actions.map fun a => if has a "name" name then rewrite f a else a }

private def without (p : Json → Bool) : Json → Json
  | .arr items => .arr (items.filter (!p ·))
  | other => other

private def captured : Program := inAction "bringIn" fun j =>
  if has j "name" "loan" && (has j "kind" "let" || has j "kind" "ref")
  then j.setObjVal! "name" "loanId" else j

private def unboundLet : Program :=
  inAction "bringIn" (without fun j => has j "kind" "let" && has j "name" "loan")

private def lostUpdate : Program :=
  inAction "bringIn" (without fun j => has j "kind" "assign" && has j "variable" "lost")

private def defaultOnMissingKey : Program := inAction "sweepLost" fun j =>
  if has j "kind" "let" then
    let value := j.getObjValD "value"
    j.setObjVal! "value" <| Json.mkObj
      [("kind", "if"), ("cond", Json.mkObj [("kind", "bool"), ("value", true)]),
        ("whenTrue", value), ("whenFalse", value)]
  else j

#guard !agrees captured "bringIn" bringIn
#guard !agrees unboundLet "bringIn" bringIn
#guard !agrees lostUpdate "bringIn" bringIn
#guard !agrees defaultOnMissingKey "sweepLost" sweepLost

#guard (cases unboundLet "bringIn" bringIn).any fun c =>
  !c.agrees && (c.label.splitOn "unbound name: loan").length == 2

#guard (cases defaultOnMissingKey "sweepLost" sweepLost).any fun c =>
  !c.agrees && !c.enabled
