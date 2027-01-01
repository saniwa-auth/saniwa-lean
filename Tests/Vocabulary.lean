import Saniwa.Prelude

namespace Saniwa.Model

structure MemberId where value : String deriving DecidableEq, Inhabited
structure BookId where value : String deriving DecidableEq, Inhabited
structure LoanId where value : String deriving DecidableEq, Inhabited
structure Ticket where value : String deriving DecidableEq, Inhabited

inductive BookState where
  | OnShelf
  | Lent (loan : LoanId)
  deriving DecidableEq, Inhabited

inductive LendError where
  | NotAvailable | LimitReached | Reserved
  deriving DecidableEq, Inhabited

structure Book where
  state : BookState
  reservedFor : Option MemberId
  deriving DecidableEq, Inhabited

structure Loan where
  book : BookId
  member : MemberId
  dueAt : Int
  deriving DecidableEq, Inhabited

structure Desk where
  isOpen : Bool
  deriving DecidableEq, Inhabited

structure World where
  books : Map BookId Book
  loans : Map LoanId Loan
  clock : Int
  members : Set MemberId
  tickets : Set Ticket
  refusals : Set MemberId
  lost : Set BookId
  desk : Desk
  deriving Inhabited

opaque inGoodStanding : MemberId → Bool
opaque withinLimit : MemberId → Bool
opaque loanIdOf : Ticket → LoanId
opaque loanPeriod : Duration

end Saniwa.Model
