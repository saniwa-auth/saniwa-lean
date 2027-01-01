import Saniwa.Syntax

rule same (flag : Bool) : Bool
  "Returns the flag"
  flag

claim "One of several proofs is complete"
  premise true
  conclusion same(true)
  proof external

claim "Every proof is incomplete"
  premise true
  conclusion same(true)
  proof external

set_option warn.sorry false

theorem w1 : Claim.«One of several proofs is complete» := sorry
theorem w2 : Claim.«One of several proofs is complete» := sorry
theorem w3 : Claim.«One of several proofs is complete» := sorry
theorem w4 : Claim.«One of several proofs is complete» := sorry
theorem w5 : Claim.«One of several proofs is complete» := sorry
theorem w6 : Claim.«One of several proofs is complete» := sorry
theorem w7 : Claim.«One of several proofs is complete» := sorry
theorem w8 : Claim.«One of several proofs is complete» := sorry
theorem good : Claim.«One of several proofs is complete» := fun _ => rfl
theorem incomplete : Claim.«Every proof is incomplete» := sorry

/--
info: proved: One of several proofs is complete (good, axioms: #[])
---
error: the proof uses sorry: Every proof is incomplete
-/
#guard_msgs in
#check_claims
