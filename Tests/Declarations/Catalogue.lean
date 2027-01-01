import Saniwa.Load
import Tests.Declarations.Ids

load_model "../Models/Declarations/Catalogue.lean"

open Saniwa.Model Subject

private def first : CopyId := ⟨"c1"⟩
private def reader : ReaderId := ⟨"r1"⟩

#guard (default : CopyId) == ⟨""⟩
#guard (default : ReaderId) == ⟨""⟩
#guard (default : ShelfCode) == ⟨""⟩
#guard (default : Condition) == .Good
#guard (default : LoanError) == .Missing
#guard (default : CopyState) == .Available
#guard (default : Hold) == .Held .Good
#guard (default : Place) == .Shelved ⟨""⟩
#guard (default : Label) == { shelf := ⟨""⟩, condition := .Good, remark := none }
#guard (default : Copy).state == .Available
#guard (default : Copy).label == (default : Label)
#guard (default : Copy).tags == Set.ofList []
#guard (default : Copy).index == Map.ofList []
#guard (default : Copy).visits == 0
#guard (default : Copy).lost == false
#guard (default : Copy).note == none
#guard (default : Copy).wait.seconds == 0
#guard (default : Copy).page == ⟨""⟩
#guard (default : Copy).nested == none

#guard ShelfCode.wellFormed ⟨"abc"⟩
#guard ShelfCode.wellFormed ⟨"Az0-._~9"⟩
#guard !ShelfCode.wellFormed ⟨""⟩
#guard !ShelfCode.wellFormed ⟨"ab"⟩
#guard !ShelfCode.wellFormed ⟨"abcdefghi"⟩
#guard !ShelfCode.wellFormed ⟨"ab c"⟩
#guard Token.wellFormed ⟨"ab-_"⟩
#guard !Token.wellFormed ⟨"ab=c"⟩
#guard Ascii.wellFormed ⟨"a ~"⟩
#guard !Ascii.wellFormed ⟨"é"⟩
#guard Line.wellFormed ⟨"é"⟩
#guard !Line.wellFormed ⟨"a\nb"⟩
#guard Lines.wellFormed ⟨"a\t\r\nb"⟩
#guard !Lines.wellFormed ⟨"a\x01b"⟩
#guard Glyphs.wellFormed ⟨"𝔸é"⟩
#guard !Glyphs.wellFormed ⟨"𝔸"⟩
#guard Remark.wellFormed ⟨""⟩
#guard !HomePage.wellFormed ⟨""⟩

#guard firstShelf == ⟨"A-1"⟩
#guard noShelf == ⟨""⟩
#guard blankLabel == { shelf := ⟨"A-1"⟩, condition := .Good, remark := some ⟨"new copy"⟩ }
#guard blankShelf == firstShelf
#guard staff == ⟨"staff"⟩
#guard shelfChoices == some ⟨"B_2~x.y"⟩
#guard labelChoices.condition == .Worn

#guard World.initial.copies == Map.ofList []
#guard World.initial.readers == Set.ofList []
#guard World.initial.latest == none
#guard World.initial.closed == false
#guard World.initial.current == { shelf := ⟨"abc"⟩, condition := .Good, remark := none }
#guard World.initial.hold == .Held .Worn
#guard World.initial.waiting == Map.ofList []
#guard World.initial.copies.get! first == (default : Copy)

private def stocked : World :=
  { World.initial with
    copies := .ofList [(first, default)]
    readers := .ofList [reader] }

#guard ((borrow first reader stocked).map fun w => (w.copies.get! first).state) ==
  some (.Borrowed reader)
#guard ((borrow first reader stocked).map (·.latest)) == some (some first)
#guard (borrow first reader World.initial).isNone
#guard ((borrow first reader stocked).bind (borrow first reader)).isNone
#guard listed stocked

#guard aliasShelf == firstShelf
#guard usual == .Good
#guard echo reader == reader
#guard (mark first).condition == .Worn
#guard ((close first World.initial { Marked := Set.ofList [] }).map fun (w, _) => w.closed) == some true

#guard heldBy (.Borrowed reader) reader
#guard heldBy .Available staff
#guard !heldBy .Available reader
#guard heldByStaff (some staff) staff
#guard !heldByStaff (some reader) reader
#guard heldByAny (.ofList [staff]) staff
#guard !heldByAny (.ofList [reader]) reader
#guard lentAs (.Borrowed staff) staff
#guard !lentAs (.Borrowed reader) reader
#guard steadyUsual
#guard steadyChoice
#guard steadyField

#guard isFirst blankLabel
#guard !isFirst default
#guard isStaff staff
#guard !isStaff reader
#guard lentToStaff (.Borrowed staff)
#guard !lentToStaff (.Borrowed reader)
#guard startsWorn default
#guard isWornHold (.Held .Worn) (.Borrowed staff)
#guard !isWornHold (.Held .Good) (.Borrowed staff)
#guard !isWornHold (.Held .Worn) (.Borrowed reader)
