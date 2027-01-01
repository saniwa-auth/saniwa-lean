import Tests.Support

register_decision_ids catalogue/design/default

#guard_msgs in
load_model "../Models/Regression/UriLiterals.lean"

open Saniwa.Model

#guard HomePage.wellFormed homePage
#guard HomePage.wellFormed ⟨"urn:isbn:0000000000"⟩
#guard !HomePage.wellFormed noHomePage

example : HomePage.wellFormed homePage = true := by decide

/--
error: "library/index" is not a URI, but LibraryPage needs a URI
---
error: "https://example.org/reading room" is not a URI, but LibraryPage needs a URI
-/
#guard_msgs in
isolated load_model "../Models/Regression/UriBadLiterals.lean"
