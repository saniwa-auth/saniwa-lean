namespace Saniwa.Ir

def format : String := "saniwa.ir"

def version : Nat := 0

def maxInt : Nat := 9007199254740991

structure Named (α : Type) where
  name : String
  value : α
  deriving Inhabited, BEq

structure MapEntry (α : Type) where
  key : α
  value : α
  deriving Inhabited, BEq

structure Branch (α : Type) where
  variant : String
  binder : Option String
  body : α
  deriving Inhabited, BEq

structure Additional (α : Type) where
  binder : String
  steps : α
  deriving Inhabited, BEq

inductive Ty where
  | bool
  | int
  | named (name : String)
  | set (elem : Ty)
  | option (inner : Ty)
  | result (ok err : Ty)
  | map (key value : Ty)
  | outcome (ok err : Ty) (recorded : String) (failures : List String)
  deriving Inhabited, BEq

inductive BinOp where
  | and | or | implies | eq | lt | le | gt | ge | add
  deriving Inhabited, BEq

inductive Quantifier where
  | «forall» | «exists»
  deriving Inhabited, BEq

inductive Expr where
  | «local» (name : String)
  | state (name : String)
  | const (name : String)
  | parameter (name : String)
  | choices (name : String)
  | setting (name : String)
  | bool (value : Bool)
  | int (value : Int)
  | text (type value : String)
  | duration (seconds : Nat)
  | none (inner : Ty)
  | some (value : Expr)
  | ok (value : Expr) (okTy errTy : Ty)
  | err (value : Expr) (okTy errTy : Ty)
  | outcomeOk (value : Expr) (okTy errTy : Ty) (recordedTy : String)
  | failed (error : Expr) (okTy errTy : Ty) (recordedTy : String)
  | recorded (error event : Expr) (okTy errTy : Ty) (recordedTy : String)
  | variant (type name : String) (payload : Option Expr)
  | record (type : String) (fields : List (Named Expr))
  | «with» (type : String) (target : Expr) (updates : List (Named Expr))
  | field (type : String) (target : Expr) (name : String)
  | setLit (elem : Ty) (items : List Expr)
  | mapLit (key value : Ty) (entries : List (MapEntry Expr))
  | mapGet (map key : Expr)
  | mapPut (map key value : Expr)
  | mapKeys (map : Expr)
  | contains (set item : Expr)
  | union (left right : Expr)
  | happened (event : String)
  | not (operand : Expr)
  | binary (op : BinOp) (left right : Expr)
  | seconds (value : Expr)
  | «if» (cond whenTrue whenFalse : Expr)
  | quantify (op : Quantifier) (set : Expr) (param : String) (body : Expr)
  | «match» (scrutinee : Expr) (scrutineeTy : Ty) (branches : List (Branch Expr))
  | call (fn : String) (args : List Expr)
  | external (name : String) (args : List Expr)
  | marked (basis : String) (body : Expr)
  deriving Inhabited, BEq

inductive Cmp where
  | eq | lt | le | gt | ge
  deriving Inhabited, BEq

inductive Proposition where
  | not (operand : Proposition)
  | and (left right : Proposition)
  | or (left right : Proposition)
  | compare (op : Cmp) (left right : Expr)
  | isError (value : Expr)
  | isDisabled (transition : String) (args : List Expr)
  | holds (value : Expr)
  deriving Inhabited, BEq

inductive Stmt where
  | require (cond : Expr)
  | assign («variable» : String) (value : Expr)
  | also (value : Expr)
  | disabled
  | apply (event : String) (value : Expr)
  | «match» (scrutinee : Expr) (scrutineeTy : Ty) (branches : List (Branch (List Stmt)))
  | run (transition : String) (args : List Expr) (additional : Option (Additional (List Stmt)))
  deriving Inhabited, BEq

inductive Bind where
  | «let» (name : String) (value : Expr)
  | letKey (name : String) (map key : Expr)
  | pick (name : String) (source : Expr) (generated : Bool)
  deriving Inhabited, BEq

def Bind.name : Bind → String
  | .«let» n _ | .letKey n _ _ | .pick n _ _ => n

inductive DocumentStatus where
  | standard | draft
  deriving Inhabited, BEq

structure Keywords where
  «section» : String
  statement : String
  deriving Inhabited, BEq

structure Document where
  id : String
  title : String
  version : String
  date : String
  status : DocumentStatus
  url : String
  keywords : Option Keywords
  deriving Inhabited, BEq

structure Actor where
  name : String
  title : String
  deriving Inhabited, BEq

inductive Level where
  | must | mustNot | required | shall | shallNot
  | should | shouldNot | recommended | notRecommended | may | optional
  | none
  deriving Inhabited, BEq

def Level.mandatory : Level → Bool
  | .must | .mustNot | .required | .shall | .shallNot => true
  | .should | .shouldNot | .recommended | .notRecommended | .may | .optional | .none => false

inductive Subject where
  | unspecified
  | actor (name : String)
  deriving Inhabited, BEq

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
  deriving Inhabited, BEq

structure DesignDecision where
  id : String
  summary : String
  reason : String
  relates : List String
  deriving Inhabited, BEq

inductive Treatment where
  | asRequired
  | «partial» (reason : String)
  | stricter (reason : String)
  deriving Inhabited, BEq

inductive BasisItem where
  | requirement (id : String) (treatment : Treatment)
  | decision (id : String)
  deriving Inhabited, BEq

structure Basis where
  id : String
  title : String
  items : List BasisItem
  deriving Inhabited, BEq

structure Param where
  name : String
  ty : Ty
  deriving Inhabited, BEq

structure Requires where
  prop : Proposition
  text : String
  deriving Inhabited, BEq

structure FunctionParam where
  name : String
  ty : Ty
  requires : Option Requires
  deriving Inhabited, BEq

inductive Charset where
  | ascii | base64url | unreserved | text | multilineText
  deriving Inhabited, BEq

structure LengthRange where
  min : Nat
  max : Nat
  deriving Inhabited, BEq

structure UnionCase where
  name : String
  payload : Option Ty
  deriving Inhabited, BEq

inductive TypeShape where
  | identifier
  | text (charset : Option Charset) (length : Option LengthRange) (uri : Bool)
  | enum (cases : List String)
  | union (cases : List UnionCase)
  | record (fields : List Param)
  | duration
  deriving Inhabited, BEq

structure TypeDecl where
  name : String
  shape : TypeShape
  missing : Expr
  basis : Option String
  deriving Inhabited, BEq

structure External where
  name : String
  summary : String
  params : List Param
  returns : Ty
  basis : String
  deriving Inhabited, BEq

structure Constant where
  name : String
  ty : Ty
  value : Expr
  basis : String
  deriving Inhabited, BEq

structure Choices where
  name : String
  ty : Ty
  value : Expr
  basis : Option String
  deriving Inhabited, BEq

structure Parameter where
  name : String
  ty : Ty
  sample : Option Expr
  checkedBy : Option String
  basis : Option String
  deriving Inhabited, BEq

inductive Evidence where
  | notModeled
  | shownBy (invariant : String)
  deriving Inhabited, BEq

structure Stance where
  actor : String
  text : String
  evidence : Evidence
  deriving Inhabited, BEq

structure SettingOption where
  name : String
  summary : String
  stances : List Stance
  deriving Inhabited, BEq

structure Setting where
  name : String
  summary : String
  within : String
  affects : List String
  default : String
  options : List SettingOption
  deriving Inhabited, BEq

structure Event where
  name : String
  fields : List Param
  maker : String
  deriving Inhabited, BEq

structure StateVar where
  name : String
  ty : Ty
  initial : Expr
  deriving Inhabited, BEq

structure Group where
  name : String
  variables : List String
  deriving Inhabited, BEq

structure Function where
  name : String
  summary : String
  params : List FunctionParam
  uses : List String
  returns : Ty
  body : Expr
  basis : Option String
  deriving Inhabited, BEq

structure Application where
  event : String
  binder : String
  steps : List Stmt
  unchanged : List String
  deriving Inhabited, BEq

structure Transition where
  name : String
  params : List Param
  binds : List Bind
  steps : List Stmt
  additional : Option Ty
  usesHistory : Bool
  uses : List String
  deriving Inhabited, BEq

inductive Response where
  | withoutResponse (reason : String)
  deriving Inhabited, BEq

structure Action where
  name : String
  summary : String
  attacker : Bool
  binds : List Bind
  steps : List Stmt
  usesHistory : Bool
  uses : List String
  response : Option Response
  deriving Inhabited, BEq

structure SettingChoice where
  setting : String
  option : String
  deriving Inhabited, BEq

structure FailsUnder where
  option : String
  counterexample : String
  deriving Inhabited, BEq

structure Invariant where
  name : String
  basis : String
  formula : Expr
  «when» : Option SettingChoice
  failsUnder : List FailsUnder
  deriving Inhabited, BEq

inductive ClaimProof where
  | pending | external
  deriving Inhabited, BEq

structure Claim where
  title : String
  proof : ClaimProof
  variables : List Param
  premise : Proposition
  conclusion : Proposition
  deriving Inhabited, BEq

structure ActionStep where
  action : String
  args : List (Named Expr)
  deriving Inhabited, BEq

structure Assignment where
  «variable» : String
  value : Expr
  deriving Inhabited, BEq

structure Counterexample where
  name : String
  settings : List SettingChoice
  start : List Assignment
  steps : List ActionStep
  deriving Inhabited, BEq

structure Model where
  documents : List Document := []
  actors : List Actor := []
  requirements : List Requirement := []
  designDecisions : List DesignDecision := []
  bases : List Basis := []
  types : List TypeDecl := []
  externals : List External := []
  constants : List Constant := []
  choices : List Choices := []
  parameters : List Parameter := []
  settings : List Setting := []
  events : List Event := []
  state : List StateVar := []
  groups : List Group := []
  history : List String := []
  functions : List Function := []
  applications : List Application := []
  transitions : List Transition := []
  actions : List Action := []
  invariants : List Invariant := []
  claims : List Claim := []
  counterexamples : List Counterexample := []
  deriving Inhabited, BEq

end Saniwa.Ir
