import Saniwa.Syntax

rule mayBorrow (member : MemberId) : Bool
  "Reports whether the member can borrow"
  withinLimit(member) [loan/limit]

transition admit (member : MemberId)
  require mayBorrow(member)
  members += member

action join
  "A member joins"
  pick member in members
  run admit(member)

invariant noRefusedMember [loan/limit]
  for all member in members:
    member not in refusals

basis loan/limit
  "A member has a limit on loans"
  stricter library/loan/limit because "The limit also applies to staff."
