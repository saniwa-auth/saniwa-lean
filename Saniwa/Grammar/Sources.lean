import Saniwa.Grammar
open Lean

namespace Saniwa

syntax saniwaLevel := (&"MUST" (&"NOT")?) <|> &"REQUIRED" <|> (&"SHALL" (&"NOT")?) <|>
  (&"SHOULD" (&"NOT")?) <|> &"RECOMMENDED" <|> (&"NOT" &"RECOMMENDED") <|>
  &"MAY" <|> &"OPTIONAL" <|> &"none"
syntax saniwaKeywords := &"none" <|> (str str)

syntax (name := saniwaActor) &"actor " ident str : saniwaDecl
syntax (name := saniwaDocument) &"document " Saniwa.docId str &"version " str &"date " str
  &"status " (&"standard" <|> &"draft") &"url " str &"keywords " saniwaKeywords : saniwaDecl
syntax (name := saniwaRequirement) &"requirement " Saniwa.ruleId str &"section " str
  &"level " saniwaLevel (&"under " Saniwa.ruleId)? &"subject " ident &"when " str &"quote " str
  &"verified " (&"yes" <|> &"no") : saniwaDecl
syntax (name := saniwaDesignDecision) &"design_decision " Saniwa.ruleId str &"reason " str
  (&"relates " Saniwa.ruleId+)? : saniwaDecl

def sourceWords : List String := ["actor", "document", "requirement", "design_decision"]

def isSourceKind (k : SyntaxNodeKind) : Bool :=
  [``saniwaActor, ``saniwaDocument, ``saniwaRequirement, ``saniwaDesignDecision].contains k

end Saniwa
