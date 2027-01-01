import Saniwa.Grammar

syntax (name := saniwaExternal) &"external " ident saniwaBinder* " : " saniwaTy (&"or " ident)?
  (saniwaMark)? (str)? : saniwaDecl
