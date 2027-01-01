import Saniwa.Lex

declare_syntax_cat sx (behavior := both)
syntax ident : sx
syntax ident noWs "(" sx,* ")" : sx
syntax ident noWs "[" sx "]" : sx
syntax:max (name := sxProj) sx noWs "." noWs rawIdent : sx
syntax "(" sx ")" : sx
syntax saniwaField := rawIdent " : " sx (",")?
syntax ident "{" saniwaField* "}" : sx
syntax (priority := high) &"ok " sx:max : sx
syntax (priority := high) &"error " ident : sx
syntax saniwaMark := atomic("[" Saniwa.ruleId) "]"
syntax saniwaRange := ident " in " sx
syntax:10 (name := sxForAll) "for " &"all " saniwaRange,+ " : " sx:10 : sx
syntax:10 "if " sx:11 (saniwaMark)? " then " sx:11 " else " sx:11 : sx
syntax:13 (name := sxWith) sx:13 " with " rawIdent " : " sx:14 : sx
syntax:25 sx:26 Saniwa.wordImplies sx:25 : sx
syntax:35 sx:35 Saniwa.wordAnd sx:36 : sx
syntax:40 (name := sxNot) (priority := high) &"not " sx:40 : sx
syntax:45 (name := sxIsSome) sx:51 Saniwa.wordIs ident noWs "(" ident ")" " where " sx:45 : sx
syntax:45 sx:51 Saniwa.wordIs (&"error" <|> &"disabled") : sx
syntax:50 sx:51 " = " sx:51 : sx
syntax:50 sx:51 " < " sx:51 : sx
syntax:50 sx:51 " in " sx:51 : sx
syntax:50 sx:51 Saniwa.wordNot "in " sx:51 : sx
syntax:65 sx:65 " + " sx:66 : sx
syntax (name := sxNum) num : sx
syntax (name := sxMarked) "(" sx saniwaMark ")" : sx
syntax:10 (name := sxForSome) "for " &"some " saniwaRange,+ " : " sx:10 : sx
syntax:30 sx:30 Saniwa.wordOr sx:31 : sx
syntax:50 sx:51 " <= " sx:51 : sx
syntax:50 sx:51 " > " sx:51 : sx
syntax:50 sx:51 " >= " sx:51 : sx
syntax (name := sxSet) "{" sx,* "}" : sx
syntax saniwaEntry := sx " => " sx
syntax (name := sxMap) "{" saniwaEntry,+ "}" : sx

declare_syntax_cat saniwaTy (behavior := both)
syntax (name := tyNamed) ident : saniwaTy
syntax (name := tyOption) (priority := high) &"Option " saniwaTy : saniwaTy
syntax (name := tySet) (priority := high) &"Set " saniwaTy : saniwaTy
syntax (name := tyMap) (priority := high) &"Map " saniwaTy saniwaTy : saniwaTy
syntax (name := tyParen) "(" saniwaTy ")" : saniwaTy
syntax saniwaBinder := "(" ident " : " saniwaTy ("where " sx)? ")"

syntax saniwaElse := notFollowedBy(&"require" <|> &"ok") ident
syntax saniwaStep := &"require " sx ("else ")? (saniwaElse)? (saniwaMark)? (&"record " sx)?
syntax saniwaPat := ident (noWs "(" (ident <|> "_") ")")?
syntax saniwaArm := atomic(saniwaPat " => ") sx (saniwaMark)?

declare_syntax_cat saniwaBody (behavior := both)
syntax (name := bodySteps) saniwaStep+ &"ok " sx : saniwaBody
syntax (name := bodyMatch) "match " sx saniwaArm+ : saniwaBody
syntax (name := bodyExpr) sx (saniwaMark)? : saniwaBody

declare_syntax_cat saniwaStmt (behavior := both)
syntax saniwaStmtPat := (&"ok " ident) <|> atomic(ident ident) <|> ident,+
syntax saniwaStmtArm := withPosition(atomic(saniwaStmtPat " => ") saniwaStmt+)
syntax saniwaAlso := &"also " "(" ident ")" "{" saniwaStmt+ "}"
syntax (name := stmtLet) "let " ident " = " sx : saniwaStmt
syntax (name := stmtRequire) &"require " sx : saniwaStmt
syntax (name := stmtPut) atomic(ident noWs "[") sx "]" " := " sx : saniwaStmt
syntax (name := stmtAssign) atomic(ident " := ") sx : saniwaStmt
syntax (name := stmtAdd) atomic(ident " += ") sx (&"when " sx)? : saniwaStmt
syntax (name := stmtDisabled) &"disabled" : saniwaStmt
syntax (name := stmtApply) &"apply " ident : saniwaStmt
syntax (name := stmtHook) atomic(&"also" noWs "(") ident ")" : saniwaStmt
syntax (name := stmtMatch) "match " sx (colGt saniwaStmtArm)+ : saniwaStmt
syntax (name := stmtRun) &"run " ident noWs "(" sx,* ")" (saniwaAlso)? : saniwaStmt

declare_syntax_cat saniwaBind (behavior := both)
syntax (name := bindPick) &"pick " ident " in " sx : saniwaBind
syntax (name := bindGenerate) &"generate " ident " in " sx : saniwaBind
syntax (name := bindLet) "let " ident " = " sx : saniwaBind

declare_syntax_cat saniwaBasis (behavior := both)
syntax &"applies " Saniwa.ruleId+ : saniwaBasis
syntax &"stricter " Saniwa.ruleId (&"because " str)? : saniwaBasis
syntax "partial " Saniwa.ruleId (&"because " str)? : saniwaBasis
syntax &"decision " Saniwa.ruleId+ : saniwaBasis

declare_syntax_cat saniwaDecl (behavior := both)
syntax (name := saniwaRule) &"rule " ident saniwaBinder* " : " saniwaTy (&"or " ident (&"records " ident)?)?
  (saniwaMark)? (str)? saniwaBody : saniwaDecl
syntax (name := saniwaBasisDecl) &"basis " Saniwa.ruleId str saniwaBasis+ : saniwaDecl
syntax (name := saniwaClaim) &"claim " str &"premise " sx &"conclusion " sx &"proof "
  (&"pending" <|> &"external") : saniwaDecl
syntax (name := saniwaTransition) &"transition " ident saniwaBinder* saniwaStmt+ : saniwaDecl
syntax (name := saniwaAction) &"action " ident (str)? saniwaBind* saniwaStmt+
  (&"no " &"response " str)? : saniwaDecl
syntax (name := saniwaAttack) &"attacker " &"action " ident (str)? saniwaBind* saniwaStmt+ :
  saniwaDecl
syntax saniwaEventField := rawIdent " : " saniwaTy
syntax (name := saniwaEvent) &"event " ident "{" saniwaEventField,+ "}" " from " ident : saniwaDecl
syntax (name := saniwaHistory) &"history " ident,+ : saniwaDecl
syntax (name := saniwaGroup) &"group " ident " = " ident,+ : saniwaDecl
syntax (name := saniwaOn) &"on " ident "(" ident ")" saniwaStmt* (&"unchanged " ident,+)? : saniwaDecl
syntax (name := saniwaInvariant) &"invariant " ident saniwaMark sx : saniwaDecl
