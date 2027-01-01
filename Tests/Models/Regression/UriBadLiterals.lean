import Saniwa.Syntax

text LibraryPage [catalogue/bad-page]
  uri

const relativePage : LibraryPage [catalogue/bad-page]
  "library/index"

const spacedPage : LibraryPage [catalogue/bad-page]
  "https://example.org/reading room"

basis catalogue/bad-page
  "The library has home pages"
  decision catalogue/design/default
