import Saniwa.Load
import Tests.Library

event CopyRecovered { book : BookId } from recoverBook

rule recoverBook (book : BookId) : CopyRecovered
  "Records that a copy is recovered"
  CopyRecovered { book : book }

history CopyRecovered

on CopyRecovered (recovered)
  lost += recovered.book
  unchanged books, loans, clock, members, tickets, refusals, desk

transition recoverCopy (bookId : BookId)
  let recovered = recoverBook(bookId)
  require bookId in books
  apply recovered

transition relayRecovery (bookId : BookId)
  run recoverCopy(bookId)

transition shelveKnown (bookId : BookId)
  books[bookId] := books[bookId] with state : OnShelf

transition recoverOrShelve (bookId : BookId)
  let recovered = recoverBook(bookId)
  require bookId in books
  match books[bookId].reservedFor
    Some holder => run shelveKnown(bookId)
    None => apply recovered

transition recoverOrReport (bookId : BookId)
  let recovered = recoverBook(bookId)
  require bookId in books
  match books[bookId].reservedFor
    Some holder =>
      lost += bookId
      also(bookId)
    None => apply recovered

action recoverOne
  "Recovers one copy"
  pick bookId in keys(books)
  run recoverCopy(bookId)

action recoverThroughRelay
  "Recovers one copy through another transition"
  pick bookId in keys(books)
  run relayRecovery(bookId)

action recoverOrShelveOne
  "Recovers a copy or shelves it"
  pick bookId in keys(books)
  run recoverOrShelve(bookId)

action recoverOrReportOne
  "Recovers a copy or reports it"
  pick bookId in keys(books)
  run recoverOrReport(bookId) also (reported) {
    tickets := tickets }

claim "An unknown copy cannot be recovered"
  premise bookId not in books
  conclusion recoverCopy(bookId) is disabled
  proof external

claim "An unknown copy cannot be reported"
  premise bookId not in books
  conclusion recoverOrReport(bookId) is disabled
  proof external

open Saniwa.Model Subject

theorem unknownCopyNotRecovered : Claim.«An unknown copy cannot be recovered» := by
  unfold Claim.«An unknown copy cannot be recovered»
  intros
  simp_all [Subject.recoverCopy]

theorem unknownCopyNotReported : Claim.«An unknown copy cannot be reported» := by
  unfold Claim.«An unknown copy cannot be reported»
  intros
  simp_all [Subject.recoverOrReport]

private def copy : BookId := ⟨"b1"⟩

private def known (reservedFor : Option MemberId) : World :=
  { (default : World) with
    books := .ofList [(copy, { state := .Lent ⟨"l1"⟩, reservedFor })] }

private def recovered (after : Option (World × Subject.History)) : Option (Bool × Bool) :=
  after.map fun r => (r.1.lost.contains copy, r.2.CopyRecovered.contains (recoverBook copy))

#guard recovered (recoverOne copy (known none) ⟨default⟩) == some (true, true)
#guard (recoverOne copy default ⟨default⟩).isNone
#guard recovered (recoverThroughRelay copy (known none) ⟨default⟩) == some (true, true)
#guard recovered (recoverOrShelveOne copy (known none) ⟨default⟩) == some (true, true)
#guard recovered (recoverOrShelveOne copy (known (some ⟨"m1"⟩)) ⟨default⟩) == some (false, false)
#guard (recoverOrShelveOne copy (known (some ⟨"m1"⟩)) ⟨default⟩).map
  (fun r => (r.1.books.get! copy).state) == some .OnShelf
#guard recovered (recoverOrReportOne copy (known none) ⟨default⟩) == some (true, true)
#guard recovered (recoverOrReportOne copy (known (some ⟨"m1"⟩)) ⟨default⟩) == some (true, false)
