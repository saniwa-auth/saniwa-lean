import Tests.Declarations.Model.Semantics.Common

namespace Tests.Model

open Lean (Json)
open Saniwa.Model Subject

private def numbers : List Int := [-3, -1, 0, 1, 2, 3, 5, 9, 10]
private def durations : List Duration := [⟨0⟩, ⟨1⟩, ⟨3⟩]
private def copySets : List (Saniwa.Model.Set CopyId) :=
  [[], [c1], [c2], [c1, c2], [c9]].map .ofList

private def reads {ν : Type} [ToValue ν] [Inhabited ν] (name : String) (value : ν)
    (lean : Saniwa.Model.Map CopyId ν → CopyId → ν) : List Case :=
  [Saniwa.Model.Map.ofList [], .ofList [(c1, value)]].flatMap fun found => copyIds.map fun id =>
    rule name [toValue found, toValue id] (lean found id)

private def readCases : List (String × List Case) :=
  [ ("copyAt", reads "copyAt" (lentTo ann) Subject.copyAt),
    ("slotAt", reads "slotAt" Slot.Empty Subject.slotAt),
    ("placeAt", reads "placeAt" Place.Cart Subject.placeAt),
    ("stateAt", reads "stateAt" (.Borrowed ann) Subject.stateAt),
    ("conditionAt", reads "conditionAt" Condition.Worn Subject.conditionAt),
    ("remarkAt", reads "remarkAt" (some ⟨"note"⟩) Subject.remarkAt),
    ("tagsAt", reads "tagsAt" (.ofList [⟨"A-1"⟩]) Subject.tagsAt),
    ("marksAt", reads "marksAt" (.ofList [(ann, 2)]) Subject.marksAt),
    ("restAt", reads "restAt" ⟨3⟩ Subject.restAt),
    ("lostAt", reads "lostAt" true Subject.lostAt),
    ("visitsAt", reads "visitsAt" 4 Subject.visitsAt),
    ("codeAt", reads "codeAt" ⟨"B-2"⟩ Subject.codeAt),
    ("holderAt", reads "holderAt" bob Subject.holderAt) ]

private def ruleCases : List (String × List Case) :=
  [ ("isAvailable", copyStates.map fun s => rule "isAvailable" [toValue s] (Subject.isAvailable s)),
    ("holderOf", copyStates.map fun s => rule "holderOf" [toValue s] (Subject.holderOf s)),
    ("isWorn", sampleCopies.map fun c => rule "isWorn" [toValue c] (Subject.isWorn c)),
    ("available", sampleCopies.map fun c => rule "available" [toValue c] (Subject.available c)),
    ("describe", sampleCopies.map fun c => rule "describe" [toValue c] (Subject.describe c)),
    ("severity", sampleCopies.map fun c => rule "severity" [toValue c] (Subject.severity c)),
    ("lendable", sampleCopies.map fun c => rule "lendable" [toValue c] (Subject.lendable c)),
    ("dueDate", numbers.map fun n => rule "dueDate" [toValue n] (Subject.dueDate n)),
    ("waited", numbers.flatMap fun now => numbers.flatMap fun since => durations.map fun wait =>
      rule "waited" [toValue now, toValue since, toValue wait] (Subject.waited now since wait)),
    ("checkReader", readerIds.flatMap fun r => [[], [ann], [bob, ann]].flatMap fun known =>
      [(0 : Int), 2].map fun now =>
        rule "checkReader" [toValue r, toValue (Saniwa.Model.Set.ofList known), toValue now]
          (Subject.checkReader r (.ofList known) now)),
    ("overlapping", copySets.flatMap fun a => copySets.map fun b =>
      rule "overlapping" [toValue a, toValue b] (Subject.overlapping a b)),
    ("wellTagged", sampleCopies.map fun c => rule "wellTagged" [toValue c] (Subject.wellTagged c)),
    ("shadowing", copySets.flatMap fun a => copyIds.map fun id =>
      rule "shadowing" [toValue a, toValue id] (Subject.shadowing a id)),
    ("heldBy", copyStates.flatMap fun s => readerIds.map fun r =>
      rule "heldBy" [toValue s, toValue r] (Subject.heldBy s r)),
    ("table", copyIds.flatMap fun a => copyIds.map fun b =>
      rule "table" [toValue a, toValue b] (Subject.table a b)),
    ("tableKeys", copyIds.flatMap fun a => copyIds.map fun b =>
      rule "tableKeys" [toValue a, toValue b] (Subject.tableKeys a b)),
    ("quotaSum", [[], [(ann, (5 : Int))], [(clerk, 7), (bob, 2)]].flatMap fun codes =>
      readerIds.map fun r =>
        rule "quotaSum" [toValue (Saniwa.Model.Map.ofList codes), toValue r]
          (Subject.quotaSum (.ofList codes) r)),
    ("isStaff", readerIds.map fun r => rule "isStaff" [toValue r] (Subject.isStaff r)),
    ("inPair", readerIds.map fun r => rule "inPair" [toValue r] (Subject.inPair r)),
    ("visited", sampleCopies.map fun c => rule "visited" [toValue c] (Subject.visited c)),
    ("labelMatches", copyIds.flatMap fun id => codes.map fun code =>
      rule "labelMatches" [toValue id, toValue code] (Subject.labelMatches id code)),
    ("inOrder", copyIds.flatMap fun a => copyIds.map fun b =>
      rule "inOrder" [toValue a, toValue b] (Subject.inOrder a b)),
    ("labelledAs", codes.flatMap fun code => copyIds.map fun id =>
      rule "labelledAs" [toValue code, toValue id] (Subject.labelledAs code id)),
    ("labelProblem", codes.map fun code =>
      rule "labelProblem" [toValue code] (Subject.labelProblem code)),
    ("isReadable", copyIds.map fun id => rule "isReadable" [toValue id] (Subject.isReadable id)),
    ("isChosen", conditions_.map fun c => rule "isChosen" [toValue c] (Subject.isChosen c)),
    ("freshDesk", numbers.map fun n => rule "freshDesk" [toValue n] (Subject.freshDesk n)) ]

private def boundedCases : List Case :=
  numbers.flatMap fun count => numbers.flatMap fun other =>
    let args := [toValue count, toValue other]
    let condition : Bool := decide ((count ≥ 0 ∧ count ≤ 9) ∧
      ((other > count ∨ ¬ other < count) ∨ other = 0))
    let required := valueCase s!"bounded requires {count} {other}" condition
      ((Eval.requires model "bounded" args).map .bool)
    if h : count ≥ 0 ∧ count ≤ 9 then
      if k : (other > count ∨ ¬ other < count) ∨ other = 0 then
        [required, rule "bounded" args (Subject.bounded count other h k)]
      else [required]
    else [required]

private def lendCases : List Case :=
  sampleCopies.flatMap fun copy => usages.flatMap fun used => [(0 : Int), 2].flatMap fun now =>
    [(ann, (0 : Int)), (bob, 2)].flatMap fun (r, at_) =>
      (Subject.checkReader r (.ofList [r]) at_).toList.flatMap fun checked =>
        let args := [toValue copy, toValue c1, toValue used, toValue now, toValue checked]
        let lent := lendWith copy c1 used now checked
        let required := valueCase s!"lend requires {used} {now}" lent.isSome
          ((Eval.requires model "lend" args).map .bool)
        required :: (lent.map fun outcome => rule "lend" args outcome).toList

private def compareRules : IO Unit := do
  for (name, cases) in ruleCases ++ readCases do agree name cases
  agree "bounded" boundedCases
  agree "lend" lendCases

#eval compareRules
private def comparedRules : List String :=
  (ruleCases ++ readCases).map (·.1) ++ ["bounded", "lend"]

#guard same comparedRules (declared "functions")

end Tests.Model
