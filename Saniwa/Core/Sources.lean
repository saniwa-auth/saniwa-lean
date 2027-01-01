namespace Saniwa.Core

inductive DocumentStatus where
  | standard | draft
  deriving Inhabited, BEq, DecidableEq, Repr

inductive Level where
  | must | mustNot | required | shall | shallNot
  | should | shouldNot | recommended | may | optional
  | none
  deriving Inhabited, BEq, DecidableEq, Repr

def Level.all : List Level :=
  [.must, .mustNot, .required, .shall, .shallNot, .should, .shouldNot, .recommended, .may,
    .optional, .none]

def Level.word : Level → String
  | .must => "MUST"
  | .mustNot => "MUST NOT"
  | .required => "REQUIRED"
  | .shall => "SHALL"
  | .shallNot => "SHALL NOT"
  | .should => "SHOULD"
  | .shouldNot => "SHOULD NOT"
  | .recommended => "RECOMMENDED"
  | .may => "MAY"
  | .optional => "OPTIONAL"
  | .none => "none"

def Level.mandatory : Level → Bool
  | .must | .mustNot | .required | .shall | .shallNot => true
  | .should | .shouldNot | .recommended | .may | .optional | .none => false

structure Keywords where
  «section» : String
  statement : String
  deriving Inhabited, BEq, DecidableEq, Repr

structure Actor where
  name : String
  title : String
  deriving Inhabited, BEq, DecidableEq, Repr

structure Document where
  id : String
  title : String
  version : String
  date : String
  status : DocumentStatus
  url : String
  keywords : Option Keywords
  deriving Inhabited, BEq, DecidableEq, Repr

inductive Subject where
  | unspecified
  | actor (name : String)
  deriving Inhabited, BEq, DecidableEq, Repr

structure Requirement where
  id : String
  title : String
  document : String
  «section» : String
  level : Level
  under : Option String
  subject : Subject
  condition : String
  quote : String
  verified : Bool
  deriving Inhabited, BEq, DecidableEq, Repr

structure DesignDecision where
  id : String
  summary : String
  reason : String
  relates : List String
  deriving Inhabited, BEq, DecidableEq, Repr

inductive Source where
  | actor (a : Actor)
  | document (d : Document)
  | requirement (r : Requirement)
  | designDecision (d : DesignDecision)
  deriving Inhabited, BEq, DecidableEq, Repr

def Source.label : Source → String
  | .actor a => a.name
  | .document d => d.id
  | .requirement r => r.id
  | .designDecision d => d.id

def mandatoryThrough (find : String → Option Requirement) : Nat → Requirement → Bool
  | 0, r => r.level.mandatory
  | fuel + 1, r =>
    r.level.mandatory || ((r.under.bind find).map (mandatoryThrough find fuel)).getD false

end Saniwa.Core
