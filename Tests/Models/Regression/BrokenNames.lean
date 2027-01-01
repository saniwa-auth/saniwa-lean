import Saniwa.Syntax

event Seen { at : Int } from see

history Seen

rule see (now : Int) : Seen
  "Records the time"
  Seen { at : now }

transition replay (now : Int)
  let seen = see(now)
  apply seen

rule usesBroken (book : BookId) : Bool
  "Calls the broken rule"
  broken(book)

on Seen (seen)
  clock := )

rule broken(book : ) : Bool
  "Has a syntax error"
  true
