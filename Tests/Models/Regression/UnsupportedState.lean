import Saniwa.Syntax

event Seen { at : Int } from see

rule see (now : Int) : Seen
  "Records the time"
  Seen { at : now }

on Seen (seen)
  clock := seen.at

transition tick (now : Int)
  clock := now
