import Lean
import Saniwa.Text
import Saniwa.Core.Sources
open Lean

namespace Saniwa

inductive Ty where
  | bool | int
  | named (name : String)
  | set (elem : Ty)
  | option (inner : Ty)
  | result (ok err : Ty)
  | map (key value : Ty)
  | outcome (ok err : Ty) (recorded : String) (failures : List String)
  deriving Inhabited, BEq

namespace Core

def showTy : Ty → String
  | .bool => "Bool"
  | .int => "Int"
  | .named n => n
  | .set e => s!"Set {grouped e (showTy e)}"
  | .option i => s!"Option {showTy i}"
  | .result o e => s!"{showTy o} or {showTy e}"
  | .map k v => s!"Map {grouped k (showTy k)} {grouped v (showTy v)}"
  | .outcome o e r _ => s!"{showTy o} or {showTy e} records {r}"
where
  grouped (t : Ty) (shown : String) : String :=
    match t with
    | .set .. | .option .. | .map .. => s!"({shown})"
    | _ => shown

def tyJson : Ty → Json
  | .bool => Json.mkObj [("kind", "bool")]
  | .int => Json.mkObj [("kind", "int")]
  | .named n => Json.mkObj [("kind", "named"), ("name", n)]
  | .set e => Json.mkObj [("kind", "set"), ("elem", tyJson e)]
  | .option i => Json.mkObj [("kind", "option"), ("inner", tyJson i)]
  | .result o e => Json.mkObj [("kind", "result"), ("ok", tyJson o), ("err", tyJson e)]
  | .map k v => Json.mkObj [("kind", "map"), ("key", tyJson k), ("value", tyJson v)]
  | .outcome o e r _ => Json.mkObj [("kind", "outcome"), ("ok", tyJson o), ("err", tyJson e),
      ("recorded", r)]

def namedIn : Ty → List String
  | .bool | .int => []
  | .named n => [n]
  | .set e => namedIn e
  | .option i => namedIn i
  | .result o e => namedIn o ++ namedIn e
  | .map k v => namedIn k ++ namedIn v
  | .outcome o e r _ => namedIn o ++ namedIn e ++ [r]

structure Info where
  ty : Ty
  ref : Syntax
  outer : Syntax := ref
  deriving Inhabited

def Info.head (i : Info) : Syntax :=
  if i.ref.getNumArgs == 4 && i.ref[0].isIdent then i.ref[0] else i.ref

structure Binder where
  id : Nat
  name : String
  ty : Ty
  ref : Syntax
  deriving Inhabited

structure Pattern where
  ctor : String
  payload : Option Ty
  binder : Option Binder
  wildcard : Bool := false
  ref : Syntax
  text : String
  deriving Inhabited

inductive Expr where
  | var (i : Info) (b : Binder)
  | state (i : Info) (name : String)
  | happened (i : Info) (event : String)
  | extern (i : Info) (fn : String) (args : Array Expr)
  | call (i : Info) (rule : String) (args : Array Expr)
  | bool (i : Info) (value : Bool)
  | none (i : Info)
  | some (i : Info) (value : Expr)
  | ctor (i : Info) (type name : String) (payload : Option Expr)
  | record (i : Info) (type : String) (fields : Array (String × Syntax × Expr))
  | update (i : Info) (target : Expr) (field : String) (fieldRef : Syntax) (value : Expr)
  | field (i : Info) (target : Expr) (name : String)
  | mapGet (i : Info) (map key : Expr)
  | mapPut (i : Info) (map key value : Expr)
  | mapKeys (i : Info) (map : Expr)
  | contains (i : Info) (set item : Expr)
  | not (i : Info) (a : Expr)
  | and (i : Info) (a b : Expr)
  | implies (i : Info) (a b : Expr)
  | eq (i : Info) (a b : Expr)
  | lt (i : Info) (a b : Expr)
  | add (i : Info) (a b : Expr) (duration : Bool)
  | forAll (i : Info) (b : Binder) (set body : Expr)
  | isSome (i : Info) (scrutinee : Expr) (b : Binder) (body : Expr)
  | ite (i : Info) (cond : Expr) (mark : Option String) (a b : Expr)
  | ok (i : Info) (value : Expr)
  | error (i : Info) (failure : Expr)
  | raw (i : Info) (name : String) (target : Option Expr)
  | text (i : Info) (value : String)
  | const (i : Info) (name : String)
  | int (i : Info) (value : Nat)
  | le (i : Info) (a b : Expr)
  | gt (i : Info) (a b : Expr)
  | ge (i : Info) (a b : Expr)
  | or (i : Info) (a b : Expr)
  | forSome (i : Info) (b : Binder) (set body : Expr)
  | durationLit (i : Info) (seconds : Nat)
  | seconds (i : Info) (value : Expr)
  | setLit (i : Info) (items : Array Expr)
  | mapLit (i : Info) (entries : Array (Expr × Expr))
  | marked (i : Info) (mark : String) (body : Expr)
  | isCase (i : Info) (scrutinee : Expr) (ctor : String) (cases : List String) (b : Binder)
      (body : Expr)
  deriving Inhabited

def Expr.info : Expr → Info
  | .var i .. | .state i .. | .happened i .. | .extern i .. | .call i .. | .bool i .. | .none i
  | .some i .. | .ctor i .. | .record i .. | .update i .. | .field i .. | .mapGet i ..
  | .mapPut i .. | .mapKeys i .. | .contains i .. | .not i .. | .and i .. | .implies i ..
  | .eq i .. | .lt i .. | .add i .. | .forAll i .. | .isSome i .. | .ite i .. | .ok i ..
  | .error i .. | .raw i .. | .text i .. | .const i .. => i
  | .int i .. | .le i .. | .gt i .. | .ge i .. | .or i .. | .forSome i .. | .durationLit i ..
  | .seconds i .. | .setLit i .. | .mapLit i .. | .marked i .. | .isCase i .. => i

def Expr.ty (e : Expr) : Ty := e.info.ty

def Expr.ref (e : Expr) : Syntax := e.info.ref

def Expr.mapInfo (f : Info → Info) : Expr → Expr
  | .var i b => .var (f i) b
  | .state i n => .state (f i) n
  | .happened i e => .happened (f i) e
  | .extern i n args => .extern (f i) n args
  | .call i n args => .call (f i) n args
  | .bool i v => .bool (f i) v
  | .none i => .none (f i)
  | .some i v => .some (f i) v
  | .ctor i t n p => .ctor (f i) t n p
  | .record i t fs => .record (f i) t fs
  | .update i t n r v => .update (f i) t n r v
  | .field i t n => .field (f i) t n
  | .mapGet i m k => .mapGet (f i) m k
  | .mapPut i m k v => .mapPut (f i) m k v
  | .mapKeys i m => .mapKeys (f i) m
  | .contains i s x => .contains (f i) s x
  | .not i a => .not (f i) a
  | .and i a b => .and (f i) a b
  | .implies i a b => .implies (f i) a b
  | .eq i a b => .eq (f i) a b
  | .lt i a b => .lt (f i) a b
  | .add i a b d => .add (f i) a b d
  | .forAll i b s body => .forAll (f i) b s body
  | .isSome i s b body => .isSome (f i) s b body
  | .ite i c m a b => .ite (f i) c m a b
  | .ok i v => .ok (f i) v
  | .error i v => .error (f i) v
  | .raw i n t => .raw (f i) n t
  | .text i v => .text (f i) v
  | .const i n => .const (f i) n
  | .int i v => .int (f i) v
  | .le i a b => .le (f i) a b
  | .gt i a b => .gt (f i) a b
  | .ge i a b => .ge (f i) a b
  | .or i a b => .or (f i) a b
  | .forSome i b s body => .forSome (f i) b s body
  | .durationLit i v => .durationLit (f i) v
  | .seconds i v => .seconds (f i) v
  | .setLit i items => .setLit (f i) items
  | .mapLit i entries => .mapLit (f i) entries
  | .marked i m body => .marked (f i) m body
  | .isCase i s c cs b body => .isCase (f i) s c cs b body

def Expr.parenthesized (outer : Syntax) (e : Expr) : Expr :=
  e.mapInfo fun i => { i with outer }

def Expr.children : Expr → Array Expr
  | .var .. | .state .. | .happened .. | .bool .. | .none .. | .text .. | .const .. => #[]
  | .extern _ _ args | .call _ _ args => args
  | .some _ v | .mapKeys _ v | .not _ v | .ok _ v | .error _ v | .field _ v _ => #[v]
  | .ctor _ _ _ p => p.toArray
  | .raw _ _ t => t.toArray
  | .record _ _ fs => fs.map (·.2.2)
  | .update _ t _ _ v => #[t, v]
  | .mapGet _ a b | .contains _ a b | .and _ a b | .implies _ a b | .eq _ a b | .lt _ a b
  | .add _ a b _ | .forAll _ _ a b | .isSome _ a _ b => #[a, b]
  | .mapPut _ a b c | .ite _ a _ b c => #[a, b, c]
  | .int .. | .durationLit .. => #[]
  | .seconds _ v | .marked _ _ v => #[v]
  | .setLit _ items => items
  | .mapLit _ entries => entries.flatMap fun (k, v) => #[k, v]
  | .le _ a b | .gt _ a b | .ge _ a b | .or _ a b | .forSome _ _ a b
  | .isCase _ a _ _ _ b => #[a, b]

partial def Expr.subexprs (e : Expr) : Array Expr :=
  e.children.foldl (init := #[e]) fun found c => found ++ c.subexprs

inductive Prop' where
  | not (ref : Syntax) (a : Prop')
  | and (ref : Syntax) (a b : Prop')
  | eq (ref : Syntax) (a b : Expr)
  | lt (ref : Syntax) (a b : Expr)
  | isError (ref : Syntax) (a : Expr)
  | isDisabled (ref : Syntax) (transition : String) (args : Array Expr)
  | holds (ref : Syntax) (a : Expr)
  | or (ref : Syntax) (a b : Prop')
  | le (ref : Syntax) (a b : Expr)
  | gt (ref : Syntax) (a b : Expr)
  | ge (ref : Syntax) (a b : Expr)
  deriving Inhabited

def Prop'.exprs : Prop' → Array Expr
  | .not _ a => a.exprs
  | .and _ a b => a.exprs ++ b.exprs
  | .eq _ a b | .lt _ a b => #[a, b]
  | .isError _ a | .holds _ a => #[a]
  | .isDisabled _ _ args => args
  | .or _ a b => a.exprs ++ b.exprs
  | .le _ a b | .gt _ a b | .ge _ a b => #[a, b]

def Prop'.disabled : Prop' → List String
  | .not _ a => a.disabled
  | .and _ a b => a.disabled ++ b.disabled
  | .isDisabled _ t _ => [t]
  | .eq .. | .lt .. | .isError .. | .holds .. | .le .. | .gt .. | .ge .. => []
  | .or _ a b => a.disabled ++ b.disabled

def Prop'.readsState (p : Prop') : Bool :=
  !p.disabled.isEmpty ||
    p.exprs.any fun e => e.subexprs.any (· matches .state ..)

structure Check where
  ref : Syntax
  cond : Expr
  negated : Bool
  failure : Expr
  mark : Option String
  record : Option Expr
  deriving Inhabited

structure ValueArm where
  pattern : Pattern
  body : Expr
  mark : Option String
  deriving Inhabited

inductive Body where
  | value (e : Expr) (mark : Option String)
  | steps (checks : Array Check) (result : Expr)
  | cases (ref : Syntax) (scrutinee : Expr) (arms : Array ValueArm)
  deriving Inhabited

def Body.exprs : Body → Array Expr
  | .value e _ => #[e]
  | .steps checks result =>
    (checks.flatMap fun c => #[c.cond, c.failure] ++ c.record.toArray).push result
  | .cases _ scrutinee arms => #[scrutinee] ++ arms.map (·.body)

inductive Update where
  | assign (value : Expr)
  | put (key value : Expr)
  | insert (item : Expr) (when_ : Option Expr)
  deriving Inhabited

def Update.exprs : Update → Array Expr
  | .assign v => #[v]
  | .put k v => #[k, v]
  | .insert item cond => #[item] ++ cond.toArray

inductive Stmt where
  | require (ref : Syntax) (cond : Expr)
  | write (ref : Syntax) (var : String) (ty : Ty) (update : Update)
  | also (ref : Syntax) (arg : Expr)
  | disabled (ref : Syntax)
  | apply (ref : Syntax) (event : String) (value : Expr)
  | cases (ref : Syntax) (scrutinee : Expr) (arms : Array (Pattern × Array Stmt))
  | run (ref : Syntax) (transition : String) (args : Array Expr)
      (extra : Option (Binder × Array Stmt))
  deriving Inhabited

def Stmt.ref : Stmt → Syntax
  | .require r .. | .write r .. | .also r .. | .disabled r | .apply r .. | .cases r ..
  | .run r .. => r

def Stmt.runName (ref : Syntax) : Syntax := ref[1]

def Stmt.exprs : Stmt → Array Expr
  | .require _ c => #[c]
  | .write _ _ _ u => u.exprs
  | .also _ a => #[a]
  | .disabled _ => #[]
  | .apply _ _ v => #[v]
  | .cases _ s _ => #[s]
  | .run _ _ args _ => args

def Stmt.blocks : Stmt → Array (Array Stmt)
  | .cases _ _ arms => arms.map (·.2)
  | .run _ _ _ extra => (extra.map (·.2)).toArray
  | .require .. | .write .. | .also .. | .disabled .. | .apply .. => #[]

partial def Stmt.nested (stmts : Array Stmt) : Array Stmt :=
  stmts.foldl (init := #[]) fun found s =>
    s.blocks.foldl (init := found.push s) fun found block => found ++ Stmt.nested block

def Stmt.writes (stmts : Array Stmt) : List String :=
  ((Stmt.nested stmts).toList.filterMap fun
    | .write _ v .. => Option.some v
    | _ => Option.none).eraseDups

def Stmt.runs (stmts : Array Stmt) : List String :=
  ((Stmt.nested stmts).toList.filterMap fun
    | .run _ t .. => Option.some t
    | _ => Option.none).eraseDups

partial def Stmt.hookWrites (stmts : Array Stmt) : List String :=
  (go stmts.toList [] false).eraseDups
where
  go : List Stmt → List String → Bool → List String
    | [], written, hooked => if hooked then written else []
    | .write _ v .. :: rest, written, hooked => go rest (written ++ [v]) hooked
    | .also .. :: rest, written, _ => go rest written true
    | .cases _ _ arms :: _, written, hooked =>
      arms.toList.flatMap fun (_, body) => go body.toList written hooked
    | .disabled _ :: _, _, _ => []
    | _ :: rest, written, hooked => go rest written hooked

inductive Bind where
  | let_ (b : Binder) (value : Expr)
  | letKey (b : Binder) (map key : Expr)
  | pick (b : Binder) (from_ : Expr) (generated : Bool)
  deriving Inhabited

def Bind.exprs : Bind → Array Expr
  | .let_ _ v => #[v]
  | .letKey _ m k => #[m, k]
  | .pick _ s _ => #[s]

structure Param where
  binder : Binder
  guard : Option (Prop' × String)
  deriving Inhabited

structure RuleDecl where
  ref : Syntax
  name : String
  params : Array Param
  ok : Ty
  failure : Option Ty
  records : Option String
  recordedFailures : List String
  summary : String
  mark : Option String
  constraints : List String
  body : Body
  usesExternals : List String := []
  deriving Inhabited

def RuleDecl.guarded (d : RuleDecl) : Bool := d.params.any (·.guard.isSome)

def RuleDecl.paramTys (d : RuleDecl) : List Ty := d.params.toList.map (·.binder.ty)

def RuleDecl.returns (d : RuleDecl) : Ty :=
  match d.failure with
  | Option.some e => .result d.ok e
  | Option.none => d.ok

def RuleDecl.sigTy (d : RuleDecl) : Ty :=
  match d.records, d.failure with
  | Option.some r, Option.some e => .outcome d.ok e r d.recordedFailures
  | _, _ => d.returns

structure TransitionDecl where
  ref : Syntax
  name : String
  params : Array Binder
  binds : Array Bind
  body : Array Stmt
  hookTy : Option Ty
  hookWrites : List String
  usesHistory : Bool
  usesExternals : List String := []
  deriving Inhabited

def TransitionDecl.paramTys (d : TransitionDecl) : List Ty := d.params.toList.map (·.ty)

structure ActionDecl where
  ref : Syntax
  name : String
  summary : String
  attacker : Bool
  response : Option String
  binds : Array Bind
  body : Array Stmt
  usesHistory : Bool
  usesExternals : List String := []
  deriving Inhabited

inductive TypeShape where
  | identifier
  | text (charset : Option Text.Charset) (length : Option (Nat × Nat)) (uri : Bool)
  | enum (cases : List String)
  | union (cases : List (String × Option Ty))
  | record (fields : List (String × Ty))
  | duration
  deriving Inhabited

structure TypeDecl where
  ref : Syntax
  name : String
  shape : TypeShape
  basis : Option String
  deriving Inhabited

structure ValueDecl where
  ref : Syntax
  name : String
  ty : Ty
  value : Expr
  basis : Option String
  choices : Bool
  deriving Inhabited

structure StateVar where
  ref : Syntax
  name : String
  ty : Ty
  initial : Expr
  deriving Inhabited

structure ExternalDecl where
  ref : Syntax
  name : String
  params : Array Binder
  ok : Ty
  failure : Option Ty
  summary : String
  basis : Option String
  deriving Inhabited

def ExternalDecl.paramTys (d : ExternalDecl) : List Ty := d.params.toList.map (·.ty)

def ExternalDecl.returns (d : ExternalDecl) : Ty :=
  match d.failure with
  | Option.some e => .result d.ok e
  | Option.none => d.ok

inductive Decl where
  | rule (d : RuleDecl)
  | transition (d : TransitionDecl)
  | action (d : ActionDecl)
  | invariant (ref : Syntax) (name mark : String) (formula : Expr) (usesHistory : Bool)
      (usesExternals : List String := [])
  | claim (ref : Syntax) (title : String) (external overState : Bool)
      (vars : Array Binder) (premise conclusion : Prop') (usesExternals : List String := [])
  | event (name : String) (fields : List (String × Ty)) (maker : String)
  | history (events : List String) (usesExternals : List String := [])
  | group (name : String) (vars : List String)
  | on (ref : Syntax) (event : String) (binder : Binder) (body : Array Stmt)
      (unchanged : List String) (usesExternals : List String := [])
  | typeDecl (d : TypeDecl)
  | valueDecl (d : ValueDecl)
  | state (ref : Syntax) (vars : Array StateVar)
  | source (declared : Source)
  | external (d : ExternalDecl)
  deriving Inhabited

def Decl.stmts : Decl → Array Stmt
  | .transition d => Stmt.nested d.body
  | .action d => Stmt.nested d.body
  | .on _ _ _ body _ _ => Stmt.nested body
  | .rule .. | .invariant .. | .claim .. | .event .. | .history .. | .group .. | .source .. => #[]
  | .external .. => #[]
  | .typeDecl .. | .valueDecl .. | .state .. => #[]

def Decl.roots (d : Decl) : Array Expr :=
  let own : Array Expr := match d with
    | .rule r =>
      (r.params.flatMap fun p => (p.guard.map (·.1.exprs)).getD #[]) ++ r.body.exprs
    | .transition t => t.binds.flatMap Bind.exprs
    | .action a => a.binds.flatMap Bind.exprs
    | .invariant _ _ _ formula _ _ => #[formula]
    | .claim _ _ _ _ _ premise conclusion _ => premise.exprs ++ conclusion.exprs
    | .event .. | .history .. | .group .. | .on .. | .source .. => #[]
    | .external .. => #[]
    | .typeDecl .. => #[]
    | .valueDecl v => #[v.value]
    | .state _ vars => vars.map (·.initial)
  own ++ d.stmts.flatMap Stmt.exprs

def Decl.exprs (d : Decl) : Array Expr := d.roots.flatMap Expr.subexprs

def Decl.calls (d : Decl) : List String :=
  (d.exprs.toList.filterMap fun
    | .call _ callee _ => Option.some callee
    | _ => Option.none).eraseDups

end Core
end Saniwa
