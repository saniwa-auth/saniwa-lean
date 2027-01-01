import Saniwa.Syntax

identifier Shelfmark

enum Binding
  Hard
  Soft

record Spine
  mark : Shelfmark
  binding : Binding
