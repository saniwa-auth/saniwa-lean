import Saniwa.Grammar

syntax (name := sxText) str : sx

declare_syntax_cat saniwaCondition (behavior := both)
syntax (name := condCharset) &"charset " ident : saniwaCondition
syntax (name := condLength) &"length " num ".." num : saniwaCondition
syntax (name := condUri) &"uri" : saniwaCondition

syntax saniwaCase := rawIdent (noWs "(" saniwaTy,* ")")?
syntax saniwaRecordField := rawIdent " : " saniwaTy
syntax saniwaEmpty := atomic("{" "}")
syntax saniwaStateLine := rawIdent " : " saniwaTy (" = " (saniwaEmpty <|> sx))?

syntax (name := saniwaIdentifier) &"identifier " ident (saniwaMark)? : saniwaDecl
syntax (name := saniwaText) withPosition(&"text " ident (saniwaMark)?
  (colGt saniwaCondition)*) : saniwaDecl
syntax (name := saniwaEnum) withPosition(&"enum " ident (saniwaMark)?
  (colGt saniwaCase)*) : saniwaDecl
syntax (name := saniwaUnion) withPosition(&"union " ident (saniwaMark)?
  (colGt saniwaCase)*) : saniwaDecl
syntax (name := saniwaRecord) withPosition(&"record " ident (saniwaMark)?
  (colGt saniwaRecordField)*) : saniwaDecl
syntax (name := saniwaDuration) &"duration " ident (saniwaMark)? : saniwaDecl
syntax (name := saniwaConst) &"const " ident " : " saniwaTy (saniwaMark)? sx : saniwaDecl
syntax (name := saniwaChoices) &"choices " ident " : " saniwaTy (saniwaMark)? sx : saniwaDecl
syntax (name := saniwaState) withPosition(&"state" (colGt saniwaStateLine)*) : saniwaDecl

namespace Saniwa

open Lean

def typeDeclKinds : List SyntaxNodeKind :=
  [``saniwaIdentifier, ``saniwaText, ``saniwaEnum, ``saniwaUnion, ``saniwaRecord,
    ``saniwaDuration]

def valueDeclKinds : List SyntaxNodeKind := [``saniwaConst, ``saniwaChoices]

def vocabularyKinds : List SyntaxNodeKind := typeDeclKinds ++ valueDeclKinds ++ [``saniwaState]

def stateBlockLabel : String := "the state block"

end Saniwa
