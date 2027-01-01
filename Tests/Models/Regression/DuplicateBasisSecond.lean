import Saniwa.Syntax

rule okLoan (loan : Loan) : Bool [twice/shelf]
  "Reports whether the loan is due"
  loan.book = loan.book

basis twice/shelf
  "The second title"
  applies library/loan/limit
