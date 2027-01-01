import Saniwa.Syntax

identifier ShelfId

state
  audited : Set ShelfId = {}

transition audit
  also(firstShelf)

action auditFirstShelf
  "Audits the first shelf"
  run audit() also (shelf) {
    audited += shelf }

const firstShelf : ShelfId [catalogue/default]
  "main"

basis catalogue/default
  "The library starts with one shelf"
  decision catalogue/design/default
