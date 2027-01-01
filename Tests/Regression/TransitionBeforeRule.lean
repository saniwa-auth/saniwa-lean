import Tests.Support
import Tests.Library

#guard_msgs in
transition Lent (bookId : BookId) (loan : LoanId)
  books[bookId] := markLent(books[bookId], loan)

#guard_msgs in
rule markLent (book : Book) (loan : LoanId) : Book
  "Marks a book as lent"
  book with state : Lent(loan)

open Saniwa.Model Subject

#guard (markLent default ⟨"l1"⟩).state == .Lent ⟨"l1"⟩
#guard ((Lent ⟨"b1"⟩ ⟨"l1"⟩ default).map fun world => (world.books.get! ⟨"b1"⟩).state) ==
  some (.Lent ⟨"l1"⟩)
