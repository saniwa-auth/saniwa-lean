import Tests.Preservation.Catalogue

action visit
  "A member visits the library again"
  pick member in members
  visits := visits + 1

/--
error: an obligation has no proof: Obligation.borrowersAreMembers.visit
---
error: an obligation has no proof: Obligation.everyGenreHasABook.visit
---
error: an obligation has no proof: Obligation.founderStays.visit
---
error: the model changed after #model_obligations, or other declarations use these names, so these declarations are missing or do not match the current model: Obligation.borrowersAreMembers.visit, Obligation.everyGenreHasABook.visit, Obligation.founderStays.visit, Reachable. Run #model_obligations once, after the last declaration of the model
-/
#guard_msgs in
#check_model

/--
error: the model changed after #model_obligations, or other declarations use these names, so these declarations are missing or do not match the current model: Obligation.borrowersAreMembers.visit, Obligation.everyGenreHasABook.visit, Obligation.founderStays.visit, Reachable. Run #model_obligations once, after the last declaration of the model
-/
#guard_msgs in
prove_obligations
