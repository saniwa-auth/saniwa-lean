import Tests.Declarations.First
import Tests.Declarations.Second

open Saniwa.Model

#guard (default : Shelfmark) == ⟨""⟩
#guard (default : Barcode) == ⟨""⟩
#guard (default : Spine) == { mark := ⟨""⟩, binding := .Hard }
#guard (default : Jacket) == { code := ⟨""⟩, wrapping := .Bare }
