import Saniwa.Syntax
import Tests.Load

event CopyFound { book : BookId } from searchShelf

event CopyLogged { book : BookId } from searchWithLog

event SearchRefused { book : BookId } from searchWithLog

rule searchShelf (book : BookId) (allowed : Bool) (present : Bool) : Option CopyFound or LendError
  "Searches the shelf for a copy"
  require allowed
    else Reserved [search/rule]
  ok (if present then Some(CopyFound { book : book }) else None)

rule searchWithLog (book : BookId) (allowed : Bool) (present : Bool)
    : Option CopyLogged or LendError records SearchRefused
  "Searches the shelf and records a refusal"
  require allowed
    else Reserved [search/rule] record SearchRefused { book : book }
  ok (if present then Some(CopyLogged { book : book }) else None)

transition noteSearch (bookId : BookId) (present : Bool)
  match searchShelf(bookId, true, present)
    NotAvailable, LimitReached, Reserved => disabled
    ok found =>
      match found
        Some copy => lost += copy.book
        None => disabled

transition noteLoggedSearch (bookId : BookId) (present : Bool)
  match searchWithLog(bookId, true, present)
    NotAvailable, LimitReached => disabled
    Reserved refused => lost += refused.book
    ok found =>
      match found
        Some copy => lost += copy.book
        None => disabled

basis search/rule
  "Only an allowed search looks at the shelf"
  applies library/loan/shelf

open Saniwa.Model Subject

private def wanted : BookId := ⟨"b1"⟩

#guard (searchShelf wanted true true).toOption.map (·.map (·.book)) == some (some wanted)
#guard (searchShelf wanted true false).toOption.map (·.isNone) == some true
#guard searchShelf wanted false true matches .error .Reserved
#guard searchWithLog wanted true true matches .ok (some _)
#guard searchWithLog wanted true false matches .ok none
#guard searchWithLog wanted false true matches .recorded .Reserved _
#guard (noteSearch wanted true default).map (·.lost.contains wanted) == some true
#guard (noteSearch wanted false default).isNone
#guard (noteLoggedSearch wanted true default).map (·.lost.contains wanted) == some true

example (book : BookId) (allowed present : Bool) (copy : CopyFound)
    (made : searchShelf book allowed present = .ok (some copy)) :
    searchShelf.raw book allowed present = .ok (some copy.data) :=
  searchShelf.gives book allowed present copy made

example (book : BookId) (allowed present : Bool) (copy : CopyLogged)
    (made : searchWithLog book allowed present = .ok (some copy)) :
    searchWithLog.raw book allowed present = .ok (some copy.data) :=
  searchWithLog.gives book allowed present copy made
