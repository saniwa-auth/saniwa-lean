import Tests.Preservation.Terminal

/-- error: an obligation has no proof: Obligation.borrowersAreMembers.borrowUnchecked -/
#guard_msgs in
#check_model

/--
info: proved 0 of 4 obligations, 3 had a proof
not proved:
  Obligation.borrowersAreMembers.borrowUnchecked
-/
#guard_msgs in
prove_obligations
