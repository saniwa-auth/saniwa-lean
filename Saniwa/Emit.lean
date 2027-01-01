import Saniwa.Emit.Decl
import Saniwa.Emit.Vocabulary
import Saniwa.External.Emit
open Lean Elab Command

namespace Saniwa.Emit

def decl : Core.Decl → CommandElabM Bool
  | .rule d => ruleDecl d
  | .transition d => transitionDecl d
  | .action d => actionDecl d
  | .invariant ref name _ formula usesHistory externals =>
    invariantDecl ref name formula usesHistory externals
  | .claim ref title _ overState vars premise conclusion externals =>
    claimDecl ref title overState vars premise conclusion externals
  | .event name fields _ => eventDecl name fields
  | .history events externals => historyDecl events externals
  | .group .. | .source .. => return true
  | .on ref event binder body _ externals => onDecl ref event binder body externals
  | .typeDecl d => typeDecl d
  | .valueDecl d => valueDecl d
  | .state ref vars => stateDecl ref vars
  | .external d => externalDecl d

end Saniwa.Emit
