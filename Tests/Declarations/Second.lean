import Saniwa.Load

load_model "../Models/Declarations/Second.lean"

structure Handwritten.Shelfmark where value : String

instance : Inhabited Handwritten.Shelfmark := ⟨⟨"s"⟩⟩
