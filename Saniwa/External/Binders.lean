import Saniwa.Env
open Lean Elab Command

namespace Saniwa

def instBinders (externals : List String) :
    CommandElabM (TSyntaxArray ``Lean.Parser.Term.bracketedBinder) :=
  externals.toArray.mapM fun name =>
    `(Lean.Parser.Term.bracketedBinderF| [$(mkCIdent (Env.externalClass name))])

end Saniwa
