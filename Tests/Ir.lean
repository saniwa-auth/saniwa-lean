import Lean
import Saniwa.Ir.Json
import Saniwa.Ir.Validate
import Tests.Ir.Sample

namespace Tests.Ir

open Lean (Json)
open Saniwa.Ir

private def stored : String := include_str "Models/Ir/sample.json"

#eval show IO Unit from do
  let written := (render sample).splitOn "\n"
  let committed := stored.splitOn "\n"
  unless written == committed do
    let line := (written.zip committed).findIdx fun (a, b) => a != b
    throw <| IO.userError s!"sample.json differs from the sample at line {line + 1}"

#guard (parse stored).toOption == some sample
#guard (parse (render sample)).toOption == some sample
#guard (decode (encode sample)).toOption == some sample
#guard (parse (render {})).toOption == some {}
#guard sample != { sample with history := [] }

#eval show IO Unit from do
  let issues := validate sample
  unless issues.isEmpty do
    throw <| IO.userError <| "\n".intercalate (issues.map toString)

#guard validate {} == []

private def distinct {α : Type} (all : List α) (name : α → String) : Bool :=
  (all.map name).eraseDups.length == all.length

#guard distinct BinOp.all BinOp.name
#guard distinct Quantifier.all Quantifier.name
#guard distinct Cmp.all Cmp.name
#guard distinct DocumentStatus.all DocumentStatus.name
#guard distinct Level.all Level.name
#guard distinct Charset.all Charset.name
#guard distinct ClaimProof.all ClaimProof.name

private def everyValue : Model :=
  { requirements := Level.all.map fun level =>
      { id := "d/r", title := "", document := "d", «section» := "", level, under := none,
        subject := .unspecified, condition := "", quote := "", verified := false }
    documents := DocumentStatus.all.map fun status =>
      { id := "d", title := "", version := "", date := "", status, url := "", keywords := none }
    types := Charset.all.map fun charset =>
      { name := "T", shape := .text (some charset) none false, missing := .text "T" "",
        basis := none }
    claims := ClaimProof.all.map fun proof =>
      { title := "t", proof, variables := [], premise := .holds (.bool true),
        conclusion := .holds (.bool true) } }

#guard (parse (render everyValue)).toOption == some everyValue

private partial def valuesOf (key : String) : Json → List String
  | .obj kvs =>
    ((kvs.get? key).bind (·.getStr?.toOption)).toList ++
      kvs.toList.flatMap fun (_, v) => valuesOf key v
  | .arr items => items.toList.flatMap (valuesOf key)
  | _ => []

private partial def connectives (j : Json) : List String :=
  (j.getObjValAs? String "kind").toOption.toList ++
    ["operand", "left", "right"].flatMap fun k =>
      match (j.getObjVal? k).toOption with
      | some child => connectives child
      | none => []

private partial def propositions : Json → List String
  | .obj kvs =>
    kvs.toList.flatMap fun (k, v) =>
      if ["premise", "conclusion", "prop"].contains k then connectives v else propositions v
  | .arr items => items.toList.flatMap propositions
  | _ => []

private def requireConstructors (inductiveName : Lean.Name) (found : List String) :
    Lean.Elab.Command.CommandElabM Unit := do
  let some (.inductInfo info) := (← Lean.getEnv).find? inductiveName
    | throwError "not an inductive type: {inductiveName}"
  for c in info.ctors do
    unless found.contains c.getString! do
      throwError "the sample has no {inductiveName} node of kind {c.getString!}"

run_cmd do
  let json := encode sample
  let kinds := valuesOf "kind" json
  for name in [``Saniwa.Ir.Ty, ``Saniwa.Ir.Expr, ``Saniwa.Ir.Stmt, ``Saniwa.Ir.Bind,
      ``Saniwa.Ir.TypeShape, ``Saniwa.Ir.Treatment, ``Saniwa.Ir.BasisItem, ``Saniwa.Ir.Subject,
      ``Saniwa.Ir.Evidence, ``Saniwa.Ir.Response] do
    requireConstructors name kinds
  requireConstructors ``Saniwa.Ir.Proposition (propositions json)
  let operators := valuesOf "op" json
  for name in [``Saniwa.Ir.BinOp, ``Saniwa.Ir.Quantifier] do
    requireConstructors name operators

private partial def edit (path : List String) (change : Json → Json) (j : Json) : Json :=
  match path with
  | [] => change j
  | step :: rest =>
    match j, step.toNat? with
    | .arr items, some i => .arr (items.modify i (edit rest change))
    | _, _ => j.setObjVal! step (edit rest change (j.getObjValD step))

private def changed (target : String) (change : Json → Json) (j : Json) : Json :=
  edit ((target.splitOn ".").filter (!·.isEmpty)) change j

private def set (key : String) (value : Json) : Json → Json := (·.setObjVal! key value)

private def remove (key : String) : Json → Json
  | .obj kvs => .obj (kvs.erase key)
  | j => j

private def push (value : Json) : Json → Json
  | .arr items => .arr (items.push value)
  | j => j

private def replace (value : Json) : Json → Json := fun _ => value

private structure Case where
  target : String
  change : Json → Json
  path : String
  message : String

#guard (decode (changed "functions.0.body.branches.0.body" (set "value" false)
  (encode sample))).toOption.any (· != sample)

private def str (s : String) : Json := .str s
private def num (i : Int) : Json := .num i

private def unreadable : List Case :=
  [⟨"", set "extra" (num 1), "$", "unknown key \"extra\""⟩,
   ⟨"functions.0.body", set "extra" true, "$.functions[0].body", "unknown key \"extra\""⟩,
   ⟨"types.0", set "cases" (.arr #[]), "$.types[0]", "unknown key \"cases\""⟩,
   ⟨"", remove "claims", "$", "missing key \"claims\""⟩,
   ⟨"functions.0", remove "returns", "$.functions[0]", "missing key \"returns\""⟩,
   ⟨"functions.0.body", remove "kind", "$.functions[0].body", "missing key \"kind\""⟩,
   ⟨"actions.0.binds.1", remove "generated", "$.actions[0].binds[1]",
     "missing key \"generated\""⟩,
   ⟨"functions.0.body", set "kind" "loop", "$.functions[0].body.kind",
     "unknown expression kind \"loop\""⟩,
   ⟨"transitions.0.steps.0", set "kind" "retry", "$.transitions[0].steps[0].kind",
     "unknown statement kind \"retry\""⟩,
   ⟨"functions.0.returns", set "kind" "list", "$.functions[0].returns.kind",
     "unknown type kind \"list\""⟩,
   ⟨"actions.0.binds.0", set "kind" "choose", "$.actions[0].binds[0].kind",
     "unknown binding kind \"choose\""⟩,
   ⟨"claims.0.premise", set "kind" "xor", "$.claims[0].premise.kind",
     "unknown proposition kind \"xor\""⟩,
   ⟨"types.0", set "kind" "alias", "$.types[0].kind",
     "unknown type declaration kind \"alias\""⟩,
   ⟨"bases.0.items.0", set "kind" "law", "$.bases[0].items[0].kind",
     "unknown basis item kind \"law\""⟩,
   ⟨"bases.0.items.0.treatment", set "kind" "ignored", "$.bases[0].items[0].treatment.kind",
     "unknown treatment kind \"ignored\""⟩,
   ⟨"bases.1.items.0.treatment", remove "reason", "$.bases[1].items[0].treatment",
     "missing key \"reason\""⟩,
   ⟨"requirements.0.subject", set "kind" "anyone", "$.requirements[0].subject.kind",
     "unknown subject kind \"anyone\""⟩,
   ⟨"settings.0.options.0.stances.0.evidence", set "kind" "claimed",
     "$.settings[0].options[0].stances[0].evidence.kind", "unknown evidence kind \"claimed\""⟩,
   ⟨"actions.3.response", set "kind" "redirect", "$.actions[3].response.kind",
     "unknown response kind \"redirect\""⟩,
   ⟨"requirements.0", set "level" "MUSTARD", "$.requirements[0].level",
     "unknown level \"MUSTARD\""⟩,
   ⟨"documents.0", set "status" "final", "$.documents[0].status",
     "unknown document status \"final\""⟩,
   ⟨"types.3", set "charset" "utf8", "$.types[3].charset", "unknown character set \"utf8\""⟩,
   ⟨"claims.0", set "proof" "done", "$.claims[0].proof", "unknown proof status \"done\""⟩,
   ⟨"functions.1.body.operand", set "op" "ne", "$.functions[1].body.operand.op",
     "unknown operator \"ne\""⟩,
   ⟨"functions.0", set "name" (num 7), "$.functions[0].name",
     "expected a string, found a number"⟩,
   ⟨"requirements.0", set "verified" "yes", "$.requirements[0].verified",
     "expected a boolean, found a string"⟩,
   ⟨"state", replace "none", "$.state", "expected an array, found a string"⟩,
   ⟨"state.0.initial", replace (.arr #[]), "$.state[0].initial",
     "expected an object, found an array"⟩,
   ⟨"requirements.2", set "under" .null, "$.requirements[2].under",
     "expected a string, found null"⟩,
   ⟨"state.1.initial", set "value" "0", "$.state[1].initial.value",
     "expected an integer, found a string"⟩,
   ⟨"state.1.initial", set "value" (.num ⟨15, 1⟩), "$.state[1].initial.value",
     "expected an integer, found a fractional number"⟩,
   ⟨"state.1.initial", set "value" (num (maxInt + 1)), "$.state[1].initial.value",
     "the integer is outside the range -9007199254740991..9007199254740991"⟩,
   ⟨"constants.0.value", set "seconds" (num (-1)), "$.constants[0].value.seconds",
     "expected a non-negative integer"⟩,
   ⟨"", set "format" "saniwa.flat", "$.format", "unsupported format \"saniwa.flat\""⟩,
   ⟨"", set "version" (num 1), "$.version", "unsupported version 1"⟩,
   ⟨"", set "version" (num 1) ∘ set "later" true, "$.version", "unsupported version 1"⟩,
   ⟨"", remove "format", "$", "missing key \"format\""⟩]

#eval show IO Unit from do
  for c in unreadable do
    match decode (changed c.target c.change (encode sample)) with
    | .ok _ => throw <| IO.userError s!"accepted: {c.path}: {c.message}"
    | .error e =>
      unless e == { path := c.path, message := c.message } do
        throw <| IO.userError s!"expected {c.path}: {c.message}, got {e}"

private def parseError (text : String) : String :=
  match parse text with
  | .ok _ => "accepted"
  | .error e => toString e

#guard parseError "{\"format\":\"saniwa.ir\",\"format\":\"saniwa.ir\"}" ==
  "$: invalid JSON: offset 30: duplicate object key \"format\""
#guard parseError "{\"a\":[{},{\"b\":1,\"\\u0062\":2}]}" ==
  "$: invalid JSON: offset 24: duplicate object key \"b\""
#guard (parseError "{").startsWith "$: invalid JSON"
#guard parseError "[]" == "$: expected an object, found an array"

private def expression (e : Expr) : Json := Encode.expr e
private def statement (s : Stmt) : Json := Encode.stmt s

private def alertExpired : Stmt :=
  .assign "alerts" (.union (.state "alerts") (.setLit (.named "LockerId") [.«local» "expired"]))

private def body (function : Nat) (e : Expr) (message : String) (key : String := "") : Case :=
  { target := s!"functions.{function}.body", change := replace (expression e),
    path := s!"$.functions[{function}].body{key}", message }

private def missingType : Json := Encode.ty (.named "Missing")

private def dated (date : String) : Case :=
  { target := "documents.0", change := set "date" date, path := "$.documents[0].date",
    message := s!"\"{date}\" is not a date in the form YYYY-MM-DD" }

private def literal (charset : Charset) (value : String) : Json → Json :=
  changed "types.3" (set "charset" charset.name) ∘
    changed "actions.0.binds.1.from.items.0" (set "value" value)

private def outsideCharset (charset : Charset) (value : String) : Case :=
  { target := "", change := literal charset value,
    path := "$.actions[0].binds[1].from.items[0].value",
    message := "the value has a character outside the charset of \"PickupCode\"" }

private def outsideLength (value : String) : Case :=
  { target := "", change := literal .text value,
    path := "$.actions[0].binds[1].from.items[0].value",
    message := "the value has a length outside the range of \"PickupCode\"" }

private def misdated : List Case :=
  ["2026-04", "2026/04/01", "2026-4-01", "2026-04-01T00:00:00Z", "+026-04-01", "2026-02-30",
    "2026-04-31", "2027-02-29", "2100-02-29", "2026-13-01", "2026-00-01", "2026-04-00"].map dated

private def misspelled : List Case :=
  ["abcde=", "abcde+", "abcde/", "abcde.", "abcde~", "abcdeé"].map (outsideCharset .base64url) ++
  ["abcde=", "abcde+", "abcde "].map (outsideCharset .unreserved) ++
  ["abcde\x1f", "abcde\x7f", "abcde\t", "abcdeé"].map (outsideCharset .ascii) ++
  ["abcde\x00", "abcde\x1f", "abcde\x7f", "abcde\u009f", "abcde\t", "abcde\n", "abcde\r"].map
    (outsideCharset .text) ++
  ["abcde\x00", "abcde\x0b", "abcde\x1f", "abcde\x7f", "abcde\u009f"].map
    (outsideCharset .multilineText) ++
  ["abcde", "abcdefghijklm", "😀😀😀😀😀"].map outsideLength

private def filled (type : Nat) (name key value : String) : Case :=
  { target := s!"types.{type}.missing", change := set key value, path := s!"$.types[{type}].missing",
    message := s!"the missing value of \"{name}\" must be the empty string of that type" }

private def nonEmptyMissing : List Case :=
  [filled 3 "PickupCode" "value" "000000",
   filled 5 "LabelText" "value" "-",
   filled 0 "LockerId" "value" "L1",
   filled 0 "LockerId" "type" "CourierId"]

private def settingCall : Expr := .call "collect" [.int 1, .int 1, .int 1, .int 1]

private def applied (value : Expr) (message : String) : Case :=
  { target := "applications.0.steps.0.value", change := replace (expression value),
    path := "$.applications[0].steps[0].value", message }

private def settingDependent : List Case :=
  [applied (.setting "lateCollection") "an application cannot depend on setting \"lateCollection\"",
   applied settingCall
     "an application cannot depend on setting \"lateCollection\", which \"collect\" uses"]

private def grace : Setting :=
  { name := "grace", summary := "", within := "locker-handbook/hold/late-collection",
    affects := [], default := "short",
    options :=
      [{ name := "short", summary := "", stances := [] },
       { name := "long", summary := "", stances := [] }] }

private def graceful : Function :=
  { name := "graceful", summary := "", params := [], uses := ["grace"], returns := .bool,
    body := .binary .eq (.setting "grace") (.variant "grace" "short" none), basis := none }

private def graced : Json → Json :=
  changed "settings" (push (Encode.setting grace)) ∘
    changed "functions" (push (Encode.function graceful)) ∘
    changed "invariants.1.formula" (replace (expression (.call "graceful" [])))

private def unchosen : Case :=
  { target := "", change := graced, path := "$.invariants[1].failsUnder[0].counterexample",
    message :=
      "counterexample \"lateCollectionAllowed\" does not choose setting \"grace\", which the invariant uses" }

private def failureMatch (free : Option String) : Expr :=
  .«match»
    (.failed (.variant "LockerState" "Free" none) .bool (.named "LockerState") "CodeRejected")
    (.outcome .bool (.named "LockerState") "CodeRejected" ["OutOfService"])
    [{ variant := "ok", binder := some "value", body := .«local» "value" },
     { variant := "Free", binder := free, body := .bool true },
     { variant := "Holding", binder := some "digest",
       body := .binary .eq (.«local» "digest") (.«local» "digest") },
     { variant := "OutOfService", binder := some "rejected",
       body := .binary .eq (.«local» "rejected") (.«local» "rejected") }]

private def broken : List Case :=
  [body 0 (.«local» "nobody") "unbound local \"nobody\"" ".name",
   body 0 (.state "nothing") "unknown state variable \"nothing\"" ".name",
   body 0 (.state "clock") "state cannot be read here",
   body 0 (.const "x") "unknown constant \"x\"" ".name",
   body 0 (.parameter "x") "unknown parameter \"x\"" ".name",
   body 0 (.choices "x") "unknown choices \"x\"" ".name",
   body 0 (.setting "x") "unknown setting \"x\"" ".name",
   body 0 (.setting "lateCollection")
     "setting \"lateCollection\" is read but not listed in uses",
   ⟨"transitions.2.steps.0.cond", replace (expression (.setting "lateCollection")),
     "$.transitions[2].steps[0].cond", "a setting can be read only by a function"⟩,
   body 0 (.text "Label" "x") "\"Label\" is not an identifier type or a text type" ".type",
   body 0 (.none (.named "Missing")) "unknown type \"Missing\"" ".inner.name",
   body 0 (.setLit (.set (.named "Missing")) []) "unknown type \"Missing\"" ".elem.elem.name",
   body 0 (.outcomeOk (.bool true) .bool .bool "Missing") "unknown event \"Missing\""
     ".recordedTy",
   body 0 (.variant "Locker" "Free" none) "\"Locker\" is not a type with cases" ".type",
   body 0 (.variant "Refusal" "Late" none) "type \"Refusal\" has no case \"Late\"" ".name",
   body 0 (.variant "LockerState" "Holding" none) "case \"Holding\" needs a payload",
   body 0 (.variant "LockerState" "Free" (some (.bool true))) "case \"Free\" takes no payload",
   body 0 (.record "Refusal" []) "\"Refusal\" is not a record type or an event" ".type",
   body 0 (.record "Label" [{ name := "size", value := .int 1 }])
     "\"Label\" has no field \"size\"" ".fields[0].name",
   body 0 (.record "Label" []) "missing field \"locker\"" ".fields",
   body 0 (.record "Label" [{ name := "locker", value := .int 1 },
       { name := "locker", value := .int 2 }]) "duplicate name \"locker\"" ".fields[1].name",
   body 0 (.record "ParcelStored" []) "only function \"store\" can create event \"ParcelStored\"",
   body 0 (.«with» "ParcelStored" (.«local» "locker") [])
     "\"ParcelStored\" is not a record type" ".type",
   body 0 (.«with» "Locker" (.«local» "locker") [{ name := "size", value := .int 1 }])
     "\"Locker\" has no field \"size\"" ".updates[0].name",
   body 0 (.field "Refusal" (.«local» "locker") "state")
     "\"Refusal\" is not a record type or an event" ".type",
   body 0 (.field "Locker" (.«local» "locker") "size") "\"Locker\" has no field \"size\""
     ".name",
   body 0 (.happened "ParcelStored") "the history can be read only by an invariant",
   body 0 (.happened "Missing") "unknown event \"Missing\"" ".event",
   body 0 (.call "nothing" []) "unknown function \"nothing\"" ".fn",
   body 0 (.call "holdEnd" []) "function \"holdEnd\" takes 1 arguments, but 0 are given" ".args",
   body 0 (.call "collect" [.int 1, .int 1, .int 1, .int 1])
     "\"collect\" uses setting \"lateCollection\", which is not listed in uses here",
   body 0 (.external "nothing" []) "unknown external \"nothing\"" ".name",
   body 0 (.external "digest" []) "external \"digest\" takes 1 arguments, but 0 are given"
     ".args",
   body 0 (.marked "none/here" (.bool true)) "unknown basis \"none/here\"" ".basis",
   body 0 (.«match» (.bool true) .bool []) "this type cannot be matched on" ".scrutineeTy",
   ⟨"functions.0.body.branches",
     push (Json.mkObj [("variant", "Free"), ("body", expression (.bool true))]),
     "$.functions[0].body.branches[3].variant", "duplicate branch \"Free\""⟩,
   ⟨"functions.0.body.branches.0", set "variant" "Broken",
     "$.functions[0].body.branches[0].variant", "the matched type has no case \"Broken\""⟩,
   ⟨"functions.0.body.branches.0", set "variant" "Broken",
     "$.functions[0].body.branches",
     "the match is not exhaustive, missing cases: Free"⟩,
   ⟨"functions.0.body.branches.0", set "binder" "x",
     "$.functions[0].body.branches[0].binder", "case \"Free\" carries no value to bind"⟩,
   ⟨"types.7.cases", replace (.arr #["Unreadable", "ok"]),
     "$.functions[8].body.scrutineeTy",
     "the error type of a matched result cannot have a case named \"ok\" or \"error\""⟩,
   ⟨"types.8.cases", push "ok", "$.transitions[1].steps[0].scrutineeTy",
     "the error type of a matched outcome cannot have a case named \"ok\""⟩,
   ⟨"functions.10.body.left", set "param" "ids", "$.functions[10].body.left.param",
     "local name \"ids\" is bound more than once in this declaration"⟩,
   ⟨"functions.0.params", push (Json.mkObj [("name", "locker"), ("ty", Encode.ty .int)]),
     "$.functions[0].params[1].name",
     "local name \"locker\" is bound more than once in this declaration"⟩,
   ⟨"functions.4.returns", set "failures" (.arr #["Lost"]),
     "$.functions[4].returns.failures[0]", "the error type has no case \"Lost\""⟩,
   ⟨"functions.3.params.0.requires", set "prop"
       (Encode.proposition (.isDisabled "tick" [.int 1])),
     "$.functions[3].params[0].requires.prop", "isDisabled can be used only in a claim"⟩,
   ⟨"claims.1.conclusion", set "transition" "nothing", "$.claims[1].conclusion.transition",
     "unknown transition \"nothing\""⟩,
   ⟨"claims.1.conclusion", set "args" (.arr #[]), "$.claims[1].conclusion.args",
     "transition \"handOver\" takes 2 arguments, but 0 are given"⟩,
   ⟨"applications.0.steps", push (statement (.require (.bool true))),
     "$.applications[0].steps[1]", "an application may contain only assignments"⟩,
   ⟨"applications.0.steps", push (statement .disabled), "$.applications[0].steps[1]",
     "an application may contain only assignments"⟩,
   ⟨"applications.0.steps", push (statement (.«match» (.bool true) .bool [])),
     "$.applications[0].steps[1]", "an application may contain only assignments"⟩,
   ⟨"applications.0.steps", push (statement (.run "tick" [.int 1] none)),
     "$.applications[0].steps[1]", "\"run\" is allowed only in a transition or an action"⟩,
   ⟨"transitions.4.steps.0.branches.0.steps.1.additional.steps",
     push (statement (.run "tick" [.int 1] none)),
     "$.transitions[4].steps[0].branches[0].steps[1].additional.steps[1]",
     "\"run\" is allowed only in a transition or an action"⟩,
   ⟨"transitions.4.steps.0.branches.0.steps.1.additional.steps",
     push (statement (.also (.int 1))),
     "$.transitions[4].steps[0].branches[0].steps[1].additional.steps[1]",
     "\"also\" is allowed only in a transition that declares additional updates"⟩,
   ⟨"transitions.4.steps.0.branches.0.steps.1.additional.steps",
     push (statement (.apply "ParcelStored" (.«local» "expired"))),
     "$.transitions[4].steps[0].branches[0].steps[1].additional.steps[1]",
     "\"apply\" is allowed only in a transition"⟩,
   ⟨"transitions.2.steps", push (statement (.also (.int 1))), "$.transitions[2].steps[2]",
     "\"also\" is allowed only in a transition that declares additional updates"⟩,
   ⟨"actions.3.steps", push (statement (.apply "ParcelStored" (.«local» "amount"))),
     "$.actions[3].steps[1]", "\"apply\" is allowed only in a transition"⟩,
   ⟨"history", replace (.arr #[]), "$.transitions[0].steps[1].branches[0].steps[0].event",
     "event \"ParcelStored\" is not in the history"⟩,
   ⟨"history", replace (.arr #[]), "$.invariants[1].formula.set.event",
     "event \"ParcelCollected\" is not in the history"⟩,
   ⟨"applications", replace (.arr #[]), "$.transitions[0].steps[1].branches[0].steps[0].event",
     "event \"ParcelStored\" has no application"⟩,
   ⟨"transitions.2.steps", push (statement (.assign "nothing" (.int 1))),
     "$.transitions[2].steps[2].variable", "unknown state variable \"nothing\""⟩,
   ⟨"actions.3.steps.0", set "transition" "nothing", "$.actions[3].steps[0].transition",
     "unknown transition \"nothing\""⟩,
   ⟨"actions.3.steps.0", set "args" (.arr #[]), "$.actions[3].steps[0].args",
     "transition \"tick\" takes 1 arguments, but 0 are given"⟩,
   ⟨"actions.3.steps.0",
     set "additional" (Json.mkObj [("binder", "x"), ("steps", .arr #[])]),
     "$.actions[3].steps[0].additional", "transition \"tick\" accepts no additional updates"⟩,
   ⟨"actions.1.uses", replace (.arr #[]), "$.actions[1].steps[0].branches[0].steps[0]",
     "\"handOver\" uses setting \"lateCollection\", which is not listed in uses here"⟩,
   ⟨"transitions.0", set "usesHistory" false, "$.transitions[0].usesHistory",
     "usesHistory must be true"⟩,
   ⟨"actions.3", set "usesHistory" true, "$.actions[3].usesHistory",
     "usesHistory must be false"⟩,
   ⟨"transitions.2.binds",
     push (Encode.bind (.pick "x" (.choices "sampleLockers") false)),
     "$.transitions[2].binds[0]", "\"pick\" is allowed only in an action"⟩,
   ⟨"functions.0", set "uses" (.arr #["nothing"]), "$.functions[0].uses[0]",
     "unknown setting \"nothing\""⟩,
   ⟨"functions.0", set "basis" "none/here", "$.functions[0].basis",
     "unknown basis \"none/here\""⟩,
   ⟨"functions.1", set "name" "isFree", "$.functions[1].name",
     "duplicate function \"isFree\""⟩,
   ⟨"events.0", set "name" "Locker", "$.events[0].name", "duplicate type name \"Locker\""⟩,
   ⟨"settings.0", set "name" "Locker", "$.settings[0].name", "duplicate type name \"Locker\""⟩,
   ⟨"types.6.fields.1", set "name" "locker", "$.types[6].fields[1].name",
     "duplicate field \"locker\""⟩,
   ⟨"types.7.cases", push "Unknown", "$.types[7].cases[2]", "duplicate case \"Unknown\""⟩,
   ⟨"types.3.length", set "min" (num 13), "$.types[3].length",
     "the minimum length exceeds the maximum length"⟩,
   ⟨"types.9.cases.1.payload", set "name" "Missing", "$.types[9].cases[1].payload.name",
     "unknown type \"Missing\""⟩,
   ⟨"types.0.missing", replace (expression (.state "clock")), "$.types[0].missing",
     "state cannot be read here"⟩,
   ⟨"externals.0", set "basis" "none/here", "$.externals[0].basis",
     "unknown basis \"none/here\""⟩,
   ⟨"constants.0", set "basis" "none/here", "$.constants[0].basis",
     "unknown basis \"none/here\""⟩,
   ⟨"parameters.0", set "checkedBy" "nothing", "$.parameters[0].checkedBy",
     "unknown function \"nothing\""⟩,
   ⟨"parameters.0", set "checkedBy" "store", "$.parameters[0].checkedBy",
     "function \"store\" takes 4 arguments, but 1 are given"⟩,
   ⟨"events.0", set "maker" "nothing", "$.events[0].maker", "unknown function \"nothing\""⟩,
   ⟨"events.0", set "maker" "isFree", "$.events[0].maker",
     "function \"isFree\" does not return event \"ParcelStored\""⟩,
   ⟨"groups.0", set "name" "clock", "$.groups[0].name",
     "group \"clock\" has the name of a state variable"⟩,
   ⟨"groups.0.variables", push "nothing", "$.groups[0].variables[2]",
     "unknown state variable \"nothing\""⟩,
   ⟨"history", push "Missing", "$.history[3]", "unknown event \"Missing\""⟩,
   ⟨"applications.0", set "event" "Missing", "$.applications[0].event",
     "unknown event \"Missing\""⟩,
   ⟨"applications.1", set "event" "ParcelStored", "$.applications[1].event",
     "duplicate application \"ParcelStored\""⟩,
   ⟨"applications.0.unchanged", push "lockers", "$.applications[0].unchanged[3]",
     "\"lockers\" is both assigned and listed as unchanged"⟩,
   ⟨"applications.0.unchanged", push "nothing", "$.applications[0].unchanged[3]",
     "unknown state variable \"nothing\""⟩,
   ⟨"applications.0", set "unchanged" (.arr #[]), "$.applications[0]",
     "the application does not say how state variable \"clock\" changes"⟩,
   ⟨"requirements.0", set "document" "nothing", "$.requirements[0].document",
     "unknown document \"nothing\""⟩,
   ⟨"requirements.3", set "level" "MUST", "$.requirements[3].level",
     "document \"pickup-guide\" declares no keywords, so the level must be \"none\""⟩,
   ⟨"requirements.0", set "id" "other/code", "$.requirements[0].id",
     "the requirement ID must start with \"locker-handbook/\""⟩,
   ⟨"requirements.0.subject", set "name" "nobody", "$.requirements[0].subject.name",
     "unknown actor \"nobody\""⟩,
   ⟨"requirements.2", set "under" "locker-handbook/none", "$.requirements[2].under",
     "unknown requirement \"locker-handbook/none\""⟩,
   ⟨"requirements.2", set "under" "pickup-guide/deposit/label", "$.requirements[2].under",
     "requirement \"pickup-guide/deposit/label\" belongs to another document"⟩,
   ⟨"requirements.1", set "under" "locker-handbook/hold/late-notice",
     "$.requirements[1].under", "the \"under\" chain is circular"⟩,
   ⟨"designDecisions.0.relates", push "locker/none", "$.designDecisions[0].relates[1]",
     "unknown requirement \"locker/none\""⟩,
   ⟨"bases.0.items.0", set "id" "locker/none", "$.bases[0].items[0].id",
     "unknown requirement \"locker/none\""⟩,
   ⟨"bases.3.items.0", set "id" "locker/none", "$.bases[3].items[0].id",
     "unknown design decision \"locker/none\""⟩,
   ⟨"actors.1", set "name" "courier", "$.actors[1].name", "duplicate actor \"courier\""⟩,
   ⟨"settings.0", set "within" "locker/none", "$.settings[0].within",
     "unknown requirement \"locker/none\""⟩,
   ⟨"settings.0", set "within" "locker-handbook/code/single-use", "$.settings[0].within",
     "requirement \"locker-handbook/code/single-use\" is mandatory, so it cannot be made a setting"⟩,
   ⟨"requirements.1", set "level" "SHALL NOT", "$.settings[0].within",
     "requirement \"locker-handbook/hold/late-collection\" is mandatory, so it cannot be made a setting"⟩,
   ⟨"settings.0.affects", push "nobody", "$.settings[0].affects[2]",
     "unknown actor \"nobody\""⟩,
   ⟨"settings.0.affects", push "operator", "$.settings[0].options[0].stances",
     "no stance for actor \"operator\""⟩,
   ⟨"settings.0.options.0.stances.0", set "actor" "operator",
     "$.settings[0].options[0].stances[0].actor",
     "actor \"operator\" is not listed in affects"⟩,
   ⟨"settings.0.options",
     replace (.arr #[Encode.settingOption { name := "refuse", summary := "", stances := [] }]),
     "$.settings[0].options", "a setting needs at least two options"⟩,
   ⟨"settings.0", set "default" "sometimes", "$.settings[0].default",
     "the default \"sometimes\" is not an option"⟩,
   ⟨"settings.0.options.0.stances.0.evidence", set "invariant" "nothing",
     "$.settings[0].options[0].stances[0].evidence.invariant", "unknown invariant \"nothing\""⟩,
   ⟨"settings.0.options.1.stances.0",
     set "evidence" (Encode.evidence (.shownBy "noLateCollection")),
     "$.settings[0].options[1].stances[0].evidence.invariant",
     "invariant \"noLateCollection\" does not apply under option \"allow\""⟩,
   ⟨"invariants.0", set "basis" "none/here", "$.invariants[0].basis",
     "unknown basis \"none/here\""⟩,
   ⟨"invariants.1", remove "when", "$.invariants[1].failsUnder",
     "failsUnder requires \"when\""⟩,
   ⟨"invariants.1.when", set "setting" "nothing", "$.invariants[1].when.setting",
     "unknown setting \"nothing\""⟩,
   ⟨"invariants.1.when", set "option" "sometimes", "$.invariants[1].when.option",
     "setting \"lateCollection\" has no option \"sometimes\""⟩,
   ⟨"invariants.1", set "failsUnder" (.arr #[]), "$.invariants[1].failsUnder",
     "no counterexample for option \"allow\""⟩,
   ⟨"invariants.1.failsUnder.0", set "option" "refuse", "$.invariants[1].failsUnder[0].option",
     "\"refuse\" is not another option of setting \"lateCollection\""⟩,
   ⟨"invariants.1.failsUnder.0", set "counterexample" "nothing",
     "$.invariants[1].failsUnder[0].counterexample", "unknown counterexample \"nothing\""⟩,
   ⟨"counterexamples.0.settings.0", set "option" "refuse",
     "$.invariants[1].failsUnder[0].counterexample",
     "counterexample \"lateCollectionAllowed\" does not choose option \"allow\""⟩,
   ⟨"counterexamples.0.settings.0", set "setting" "nothing",
     "$.counterexamples[0].settings[0].setting", "unknown setting \"nothing\""⟩,
   ⟨"counterexamples.0.start.0", set "variable" "nothing",
     "$.counterexamples[0].start[0].variable", "unknown state variable \"nothing\""⟩,
   ⟨"counterexamples.0.start.1", set "value" (expression (.state "clock")),
     "$.counterexamples[0].start[1].value", "state cannot be read here"⟩,
   ⟨"counterexamples.0", set "settings" (.arr #[]), "$.counterexamples[0].steps[0].action",
     "action \"collectParcel\" uses setting \"lateCollection\", which the counterexample does not choose"⟩,
   ⟨"counterexamples.0.steps.0", set "action" "nothing",
     "$.counterexamples[0].steps[0].action", "unknown action \"nothing\""⟩,
   ⟨"counterexamples.0.steps.0.args.0", set "name" "door",
     "$.counterexamples[0].steps[0].args[0].name",
     "action \"collectParcel\" has no pick \"door\""⟩,
   ⟨"counterexamples.0.steps.0.args.0", set "name" "door", "$.counterexamples[0].steps[0].args",
     "no value for pick \"id\""⟩,
   ⟨"functions.6.body.branches.1.body", replace (expression (.«local» "holder")),
     "$.functions[6].body.branches[1].body.name", "unbound local \"holder\""⟩,
   ⟨"functions.10.body.right.right", replace (expression (.«local» "other")),
     "$.functions[10].body.right.right.name", "unbound local \"other\""⟩,
   ⟨"transitions.4.steps.0.branches.1.steps", push (statement alertExpired),
     "$.transitions[4].steps[0].branches[1].steps[1].value.right.items[0].name",
     "unbound local \"expired\""⟩,
   ⟨"functions.7.body.branches.1", set "binder" "parsed",
     "$.functions[7].body.branches[1].binder",
     "local name \"parsed\" is bound more than once in this declaration"⟩,
   ⟨"actions.0.binds.1", set "name" "id", "$.actions[0].binds[1].name",
     "local name \"id\" is bound more than once in this declaration"⟩,
   ⟨"transitions.4.steps.0.branches.0.steps.1.additional", set "binder" "held",
     "$.transitions[4].steps[0].branches[0].steps[1].additional.binder",
     "local name \"held\" is bound more than once in this declaration"⟩,
   ⟨"functions.4.returns", set "recorded" "Missing", "$.functions[4].returns.recorded",
     "unknown event \"Missing\""⟩,
   ⟨"state.1.ty", replace (missingType), "$.state[1].ty.name", "unknown type \"Missing\""⟩,
   ⟨"transitions.2.params.0.ty", replace (missingType), "$.transitions[2].params[0].ty.name",
     "unknown type \"Missing\""⟩,
   ⟨"claims.0.variables.0.ty", replace (missingType), "$.claims[0].variables[0].ty.name",
     "unknown type \"Missing\""⟩,
   ⟨"events.0.fields.0.ty", replace (missingType), "$.events[0].fields[0].ty.name",
     "unknown type \"Missing\""⟩,
   ⟨"externals.0.returns", replace (missingType), "$.externals[0].returns.name",
     "unknown type \"Missing\""⟩,
   ⟨"types.3", set "basis" "none/here", "$.types[3].basis", "unknown basis \"none/here\""⟩,
   ⟨"choices.0", set "basis" "none/here", "$.choices[0].basis", "unknown basis \"none/here\""⟩,
   ⟨"parameters.0", set "basis" "none/here", "$.parameters[0].basis",
     "unknown basis \"none/here\""⟩]

private def sections : List (String × String × String × String) :=
  [("documents", "document", "id", "locker-handbook"),
   ("actors", "actor", "name", "courier"),
   ("requirements", "requirement", "id", "locker-handbook/code/single-use"),
   ("designDecisions", "design decision", "id", "locker/design/one-parcel"),
   ("bases", "basis", "id", "locker/basis/single-use"),
   ("types", "type name", "name", "LockerId"),
   ("externals", "external", "name", "digest"),
   ("constants", "constant", "name", "holdDuration"),
   ("choices", "choices", "name", "sampleCodes"),
   ("parameters", "parameter", "name", "receiptBase"),
   ("settings", "type name", "name", "lateCollection"),
   ("events", "type name", "name", "ParcelStored"),
   ("state", "state variable", "name", "lockers"),
   ("groups", "group", "name", "records"),
   ("functions", "function", "name", "isFree"),
   ("applications", "application", "event", "ParcelStored"),
   ("transitions", "transition", "name", "deposit"),
   ("actions", "action", "name", "depositParcel"),
   ("invariants", "invariant", "name", "usedCodesAreNotHeld"),
   ("claims", "claim", "title", "An unreadable label names no locker"),
   ("counterexamples", "counterexample", "name", "lateCollectionAllowed")]

private def repeatFirst : Json → Json
  | .arr items => .arr (items ++ items.extract 0 1)
  | j => j

private def length (section_ : String) : Nat :=
  (((encode sample).getObjVal? section_).bind Json.getArr?).toOption.map (·.size) |>.getD 0

private def duplicated : List Case :=
  sections.map fun (section_, what, key, name) =>
    ⟨section_, repeatFirst, s!"$.{section_}[{length section_}].{key}",
      s!"duplicate {what} \"{name}\""⟩

private def repeated : List Case :=
  [⟨"history", repeatFirst, "$.history[3]", "duplicate history event \"ParcelStored\""⟩,
   ⟨"groups.0.variables", repeatFirst, "$.groups[0].variables[2]",
     "duplicate state variable \"lockers\""⟩,
   ⟨"applications.0.unchanged", repeatFirst, "$.applications[0].unchanged[3]",
     "duplicate unchanged variable \"clock\""⟩,
   ⟨"functions.4.uses", repeatFirst, "$.functions[4].uses[1]",
     "duplicate setting \"lateCollection\""⟩,
   ⟨"settings.0.affects", repeatFirst, "$.settings[0].affects[2]",
     "duplicate actor \"courier\""⟩,
   ⟨"settings.0.options", repeatFirst, "$.settings[0].options[2].name",
     "duplicate option \"refuse\""⟩,
   ⟨"settings.0.options.0.stances", repeatFirst, "$.settings[0].options[0].stances[2].actor",
     "duplicate stance of actor \"courier\""⟩,
   ⟨"invariants.1.failsUnder", repeatFirst, "$.invariants[1].failsUnder[1].option",
     "duplicate option \"allow\""⟩,
   ⟨"counterexamples.0.settings", repeatFirst, "$.counterexamples[0].settings[1].setting",
     "duplicate setting \"lateCollection\""⟩,
   ⟨"counterexamples.0.start", repeatFirst, "$.counterexamples[0].start[2].variable",
     "duplicate state variable \"lockers\""⟩,
   ⟨"counterexamples.0.steps.0.args", repeatFirst, "$.counterexamples[0].steps[0].args[2].name",
     "duplicate name \"id\""⟩]

private def issuesOf (target : String) (change : Json → Json) : IO (List Issue) :=
  match decode (changed target change (encode sample)) with
  | .ok m => pure (validate m)
  | .error e => throw <| IO.userError s!"{target} is unreadable: {e}"

#eval show IO Unit from do
  let mut missed : List String := []
  let unbindable := body 0 (failureMatch (some "free")) "case \"Free\" carries no value to bind"
    ".branches[1].binder"
  for c in broken ++ misdated ++ misspelled ++ nonEmptyMissing ++ settingDependent ++
      [unbindable, unchosen] ++ duplicated ++ repeated do
    let issues ← issuesOf c.target c.change
    unless issues.contains { path := c.path, message := c.message } do
      missed := missed ++
        [s!"expected {c.path}: {c.message}, got [{"; ".intercalate (issues.map toString)}]"]
  unless missed.isEmpty do throw <| IO.userError ("\n".intercalate missed)

private def allowed : List (String × (Json → Json)) :=
  [("documents.0", set "date" "2028-02-29"),
   ("documents.0", set "date" "2000-02-29"),
   ("documents.0", set "date" "2026-12-31"),
   ("", literal .base64url ""),
   ("", literal .base64url "AZaz09-_"),
   ("", literal .unreserved "AZaz09-._~"),
   ("", literal .ascii " !az}~"),
   ("", literal .text " ~\u00a0é😀\uffff"),
   ("", literal .multilineText "\t\n\r ~é😀"),
   ("", literal .text "abcdef"),
   ("", literal .text "abcdefghijkl"),
   ("", literal .text "😀😀😀😀😀😀😀😀😀😀😀😀"),
   ("choices.1.value.items.0", set "value" "\n="),
   ("invariants.0.formula", replace (expression settingCall)),
   ("invariants.1.formula", replace (expression settingCall)),
   ("functions.0.body", replace (expression (failureMatch none))),
   ("", changed "counterexamples.0.settings"
       (push (Encode.settingChoice { setting := "grace", option := "long" })) ∘ graced)]

#eval show IO Unit from do
  for (target, change) in allowed do
    let issues ← issuesOf target change
    unless issues.isEmpty do
      throw <| IO.userError s!"{target}: {"; ".intercalate (issues.map toString)}"

#eval show IO Unit from do
  let issues ← issuesOf "" <|
    changed "functions.0.body" (replace (expression (.«local» "first"))) ∘
      changed "history" (push "Second") ∘
      changed "invariants.0" (set "basis" "third/one")
  unless issues.map toString ==
      ["$.history[3]: unknown event \"Second\"",
       "$.functions[0].body.name: unbound local \"first\"",
       "$.invariants[0].basis: unknown basis \"third/one\""] do
    throw <| IO.userError ("\n".intercalate (issues.map toString))

#guard validate
    { constants := [{ name := "big", ty := .int, value := .int (maxInt + 1), basis := "a/b" }]
      bases := [{ id := "a/b", title := "", items := [] }] } ==
  [{ path := "$.constants[0].value.value",
     message := "the integer is outside the supported range" }]

#guard validate
    { constants := [{ name := "long", ty := .int, value := .duration (maxInt + 1), basis := "a/b" }]
      bases := [{ id := "a/b", title := "", items := [] }] } ==
  [{ path := "$.constants[0].value.seconds",
     message := "the integer is outside the supported range" }]

private def bounded (min max : Nat) : Model :=
  { types :=
      [{ name := "T", shape := .text none (some { min, max }) false, missing := .text "T" "",
         basis := none }] }

#guard validate (bounded 0 maxInt) == []

#guard validate (bounded 0 (maxInt + 1)) ==
  [{ path := "$.types[0].length.max", message := "the integer is outside the supported range" }]

#guard validate (bounded (maxInt + 1) (maxInt + 1)) ==
  [{ path := "$.types[0].length.min", message := "the integer is outside the supported range" },
   { path := "$.types[0].length.max", message := "the integer is outside the supported range" }]

end Tests.Ir
