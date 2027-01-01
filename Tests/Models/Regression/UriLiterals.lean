import Saniwa.Syntax

text HomePage [catalogue/default]
  uri

const homePage : HomePage [catalogue/default]
  "https://example.org/library"

const noHomePage : HomePage [catalogue/default]
  ""

basis catalogue/default
  "The library has one home page"
  decision catalogue/design/default
