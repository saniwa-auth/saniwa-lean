import Saniwa.Load

load_model "../Models/Declarations/First.lean"

namespace Saniwa.Model.Handwritten

structure Shelfmark where value : String
structure Barcode where value : String

end Saniwa.Model.Handwritten

instance : Inhabited Saniwa.Model.Handwritten.Barcode := ⟨⟨"b"⟩⟩
