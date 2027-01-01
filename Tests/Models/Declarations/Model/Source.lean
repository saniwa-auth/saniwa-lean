import Saniwa.Syntax

actor Borrower "Borrower"

requirement nowhere/loan
  "Check each loan"
  section "1"
  level none
  subject Borrower
  when "A reader borrows a copy"
  quote "The desk checks each loan"
  verified no
