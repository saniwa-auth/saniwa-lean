import Saniwa.Syntax

event Renewed { book : BookId, at : Int } from renew

event Extended { at : Int } from extend

rule renew (previous : Option Renewed) (book : BookId) (now : Int) : Renewed
  "Renews a loan"
  Renewed { book : book, at : now }

rule extend (previous : Extended) (now : Int) : Extended
  "Extends a loan that was extended"
  Extended { at : now }

rule extendTwice (previous : Extended) (now : Int) : Extended
  "Extends twice"
  extend(extend(previous, now), now)

rule renewTwice (book : BookId) (now : Int) : Renewed
  "Renews twice"
  renew(Some(renew(None, book, now)), book, now)

event Stamped { at : Int } from stamp

rule stamp (previous : Option Stamped) (earlier : Set Stamped)
    (byMember : Map MemberId Stamped) (now : Int) : Stamped
  "Stamps with earlier stamps at hand"
  Stamped { at : now }

rule stampAfter (previous : Stamped where previous.at < now) (earlier : Set Stamped)
    (byMember : Map MemberId Stamped) (now : Int) : Stamped
  "Stamps after an earlier stamp"
  stamp(Some(previous), earlier, byMember, now)

rule stampIfLater (previous : Stamped) (earlier : Set Stamped) (byMember : Map MemberId Stamped)
    (now : Int) : Stamped
  "Stamps only when time has passed"
  if previous.at < now then stampAfter(previous, earlier, byMember, now) else previous

event Ticked { at : Int } from tick

event Advanced { at : Int } from advance

rule tick (previous : Ticked where previous.at < now) (now : Int) : Ticked
  "Ticks after an earlier tick"
  Ticked { at : now }

rule tickIfLater (previous : Ticked) (now : Int) : Ticked
  "Ticks only when time has passed"
  if previous.at < now then tick(previous, now) else previous

rule advance (previous : Option Advanced where previous = None) (now : Int) : Advanced
  "Advances from nothing"
  Advanced { at : now }

rule advanceFromNothing (now : Int) : Advanced
  "Advances from nothing"
  advance(None, now)
