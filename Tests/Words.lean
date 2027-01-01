import Saniwa.Load

example (rule basis claim premise conclusion proof pending external transition action attacker
    invariant require ok error when disabled pick generate run also no response all implies and
    not applies stricter because decision is event history group on unchanged record records or
    apply : Nat) : Nat :=
  rule + basis + claim + premise + conclusion + proof + pending + external + transition + action +
  attacker + invariant + require + ok + error + when + disabled + pick + generate + run + also +
  no + response + all + implies + and + not + applies + stricter + because + decision + is +
  event + history + group + on + unchanged + record + records + or + apply

/--
info: reserved: [from, else, let, match, in, for, with, partial, where, if, then, at]
-/
#guard_msgs in
run_cmd do
  let tokens := Lean.Parser.getTokenTable (← Lean.getEnv)
  let words := ["rule", "basis", "claim", "premise", "conclusion", "proof", "pending", "external",
    "transition", "action", "attacker", "invariant", "require", "ok", "error", "when", "disabled",
    "pick", "generate", "run", "also", "no", "response", "all", "implies", "and", "not", "applies",
    "stricter", "because", "decision", "is", "event", "from", "history", "group", "on",
    "unchanged", "record", "records", "or", "apply", "Option", "Set", "Map", "else", "let",
    "match", "in", "for", "with", "partial", "where", "if", "then", "at"]
  Lean.logInfo m!"reserved: {words.filter fun w => (tokens.find? w).isSome}"
