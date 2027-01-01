import Saniwa.Emit.Decl
import Saniwa.Emit.Vocabulary
open Lean Elab Command

namespace Saniwa.Emit

def decl : Core.Decl → CommandElabM Bool
  | .rule d => ruleDecl d
  | .transition d => transitionDecl d
  | .action d => actionDecl d
  | .invariant ref name _ formula usesHistory => invariantDecl ref name formula usesHistory
  | .claim ref title _ overState vars premise conclusion =>
    claimDecl ref title overState vars premise conclusion
  | .event name fields _ => eventDecl name fields
  | .history events => historyDecl events
  | .group .. | .source .. => return true
  | .on ref event binder body _ => onDecl ref event binder body
  | .typeDecl d => typeDecl d
  | .valueDecl d => valueDecl d
  | .state ref vars => stateDecl ref vars

end Saniwa.Emit
