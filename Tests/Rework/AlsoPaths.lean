import Tests.Library
import Tests.Semantics.Compare
import Tests.Semantics.Scope

transition reportCopy (bookId : BookId)
  lost += bookId
  also(bookId)

transition reportEither (bookId : BookId)
  match books[bookId].reservedFor
    Some holder =>
      lost += bookId
      also(bookId)
    None =>
      also(bookId)

transition shelveReported (bookId : BookId)
  books[bookId] := books[bookId] with state : OnShelf
  also(bookId)

action reportAndRefuse
  "Writes another state variable in a branch of the additional updates"
  pick bookId in keys(books)
  pick member in members
  run reportCopy(bookId) also (reported) {
    match books[reported].reservedFor
      Some holder => refusals += holder
      None => members += member }

action reportOnEitherPath
  "Runs a transition that has one additional update on each path"
  pick bookId in keys(books)
  run reportEither(bookId) also (reported) {
    tickets := tickets
    clock := clock + loanPeriod }

action shelveAndNote
  "Reads the state before the action in the additional updates"
  pick bookId in keys(books)
  run shelveReported(bookId) also (shelved) {
    lost += shelved
      when books[shelved].state = OnShelf }

open Tests.Semantics Saniwa.Model Subject

private def program : Program := Program.parse (ir_literal%)

private def world : World :=
  { (default : World) with
    books := .ofList [(b1, { state := .Lent l1, reservedFor := some m1 })]
    members := .ofList [m2] }

#guard (reportAndRefuse b1 m2 world).map
  (fun w => (w.lost.contains b1, w.refusals.contains m1)) == some (true, true)

#guard (shelveAndNote b1 world).map
  (fun w => ((w.books.get! b1).state, w.lost.contains b1)) == some (.OnShelf, false)

#eval expectAgreement program "reportAndRefuse" reportAndRefuse
#eval expectAgreement program "reportOnEitherPath" reportOnEitherPath
#eval expectAgreement program "shelveAndNote" shelveAndNote

#guard_msgs in
#check_action_scopes
