import Tests.Library
import Tests.Semantics.Compare
import Tests.Semantics.Scope

load_model "../Models/Expressions.lean"

open Lean Tests.Semantics Saniwa.Model Subject

private def program : Program := Program.parse (ir_literal%)

#guard [0, 1, 600, 601].map (holdCurrent 0) == [true, true, true, false]
#guard [0, 1, 600, 601].map (holdExpired 0) == [false, false, false, true]
#guard [0, 1, 600, 601].map (holdEarly 0) == [true, true, false, false]
#guard [0, 1, 600, 601].map (holdAged 0) == [false, false, true, true]
#guard [0, 1, 600, 601].map (holdWithin 0 · ⟨600⟩) == [true, true, true, false]
#guard [0, 1, 599, 600, 601].map (fun s => longLifetime ⟨s⟩) == [true, false, false, true, true]
#guard largest 1 == 9007199254740992

#guard andThenOr false false true == true
#guard orThenAnd true false false == true
#guard notThenOr false true == true
#guard orThenImplies true false false == false
#guard impliesThenOr true false true == true

#guard wanted (.ofList [b1, b2]) b2 == true
#guard wanted (.ofList [b1]) b2 == false
#guard wanted (.ofList []) b2 == false
#guard overlapping (.ofList [b1, b2]) (.ofList [b2]) == true
#guard overlapping (.ofList [b1]) (.ofList [b2]) == false

#guard [0, 1, 2, 3, 4].map smallCount == [false, true, false, true, false]
#guard eitherMember m2 m1 m2 == true
#guard eitherMember outsider m1 m2 == false
#guard unlent { state := .OnShelf, reservedFor := none } == true
#guard unlent { state := .Lent l1, reservedFor := none } == false
#guard holdsLoan { state := .Lent l1, reservedFor := none } l1 == true
#guard holdsLoan { state := .Lent l1, reservedFor := none } l2 == false
#guard holdsLoan { state := .OnShelf, reservedFor := none } l1 == false

#guard refusalLevel { state := .OnShelf, reservedFor := none } false == 0
#guard refusalLevel { state := .Lent l1, reservedFor := none } false == 1
#guard refusalLevel { state := .OnShelf, reservedFor := none } true == 3
#guard markedBook t1 == some b1
#guard markedBook absentTicket == none
#guard markedBook foreignTicket == none
#guard [t1, absentTicket, foreignTicket].map markShelf == [0, 1, 7]
#guard [t1, absentTicket, foreignTicket].map unreadable == [false, true, false]
#guard [t1, foreignTicket].map scannedShelf == [0, 4]
#guard [t1, foreignTicket].map scanFailed == [false, true]

#guard (Subject.settle l2 ({} : Fixture).world).isNone

section

local instance : Domain Int := domainOf [0, 1, 600, 601]
local instance : Domain Duration := domainOf [⟨0⟩, ⟨1⟩, ⟨600⟩, ⟨601⟩]

#eval expectAgreement program "holdCurrent" holdCurrent
#eval expectAgreement program "holdExpired" holdExpired
#eval expectAgreement program "holdEarly" holdEarly
#eval expectAgreement program "holdAged" holdAged
#eval expectAgreement program "holdWithin" holdWithin
#eval expectAgreement program "longLifetime" longLifetime
#eval expectAgreement program "largest" largest

end

section

local instance : Domain Ticket := domainOf [t1, absentTicket, foreignTicket]
local instance : Domain (Set BookId) :=
  ⟨[[], [b1], [b2, absentBook]].map fun xs => (.ofList xs, .mkSet (xs.map toValue))⟩

#eval expectAgreement program "andThenOr" andThenOr
#eval expectAgreement program "orThenAnd" orThenAnd
#eval expectAgreement program "notThenOr" notThenOr
#eval expectAgreement program "orThenImplies" orThenImplies
#eval expectAgreement program "impliesThenOr" impliesThenOr
#eval expectAgreement program "comparesThenOr" comparesThenOr
#eval expectAgreement program "wanted" wanted
#eval expectAgreement program "overlapping" overlapping
#eval expectAgreement program "eitherMember" eitherMember
#eval expectAgreement program "smallCount" smallCount
#eval expectAgreement program "unlent" unlent
#eval expectAgreement program "holdsLoan" holdsLoan
#eval expectAgreement program "reservedBy" reservedBy
#eval expectAgreement program "freeCopy" freeCopy
#eval expectAgreement program "lendable" lendable
#eval expectAgreement program "refusalLevel" refusalLevel
#eval expectAgreement program "lentAnyway" lentAnyway
#eval expectAgreement program "markedBook" markedBook
#eval expectAgreement program "markShelf" markShelf
#eval expectAgreement program "unreadable" unreadable
#eval expectAgreement program "scannedShelf" scannedShelf
#eval expectAgreement program "scanFailed" scanFailed

end

#eval expectAgreement program "scanMark" scanMark
#eval expectAgreement program "discardMark" discardMark
#eval expectAgreement program "scanAtShelf" scanAtShelf
#eval expectAgreement program "enrolPair" enrolPair
#eval expectAgreement program "settleLoan" settleLoan
#eval expectAgreement program "dueNotNegative" dueNotNegative
#eval expectAgreement program "somebodyCanReturn" somebodyCanReturn

#guard exercised program "scanMark" scanMark
#guard exercised program "discardMark" discardMark
#guard exercised program "scanAtShelf" scanAtShelf
#guard exercised program "enrolPair" enrolPair
#guard exercised program "settleLoan" settleLoan
#guard exercised program "dueNotNegative" dueNotNegative
#guard exercised program "somebodyCanReturn" somebodyCanReturn

#guard_msgs in
#check_action_scopes
