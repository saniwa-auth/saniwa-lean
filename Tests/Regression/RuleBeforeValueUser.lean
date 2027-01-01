import Tests.Support
import Tests.Library

#guard_msgs in
rule Lent (book : Book) (loan : LoanId) : Bool
  "Reports whether marking changes the book"
  not markLent(book, loan) = book

#guard_msgs in
rule markLent (book : Book) (loan : LoanId) : Book
  "Builds the value while the rule with the same name waits for this rule"
  book with state : Lent(loan)

open Saniwa.Model Subject

#guard (markLent default ⟨"l1"⟩).state == .Lent ⟨"l1"⟩
#guard Lent default ⟨"l1"⟩
