import Saniwa.Core.Sources
import Saniwa.Ir.Json
import Saniwa.Ir.Validate

namespace Tests.Sources.Strength

open Saniwa

#guard Core.Level.all.map Core.Level.word == Ir.Level.all.map Ir.Level.name

private def coreChain (levels : List Core.Level) : List Core.Requirement :=
  levels.zipIdx.map fun (level, i) =>
    { id := s!"d/r{i}", title := "t", document := "d", «section» := "1", level,
      under := if i + 1 < levels.length then some s!"d/r{i + 1}" else none,
      subject := .unspecified, condition := "c", quote := "q", verified := false }

private def coreMandatory (levels : List Core.Level) : Bool :=
  let all := coreChain levels
  all.head?.any <| Core.mandatoryThrough (fun id => all.find? (·.id == id)) all.length

private def irLevel (level : Core.Level) : Ir.Level :=
  (Ir.Level.all.find? (·.name == level.word)).getD .none

private def irChain (levels : List Core.Level) : List Ir.Requirement :=
  (coreChain levels).map fun r =>
    { id := r.id, title := r.title, document := r.document, «section» := r.«section»,
      level := irLevel r.level, under := r.under, subject := .unspecified,
      condition := r.condition, quote := r.quote, verified := r.verified }

private def irMandatory (levels : List Core.Level) : Bool :=
  let model : Ir.Model :=
    { requirements := irChain levels
      settings :=
        [{ name := "s", summary := "", within := "d/r0", affects := [], default := "",
           options := [] }] }
  (Ir.validate model).any fun issue =>
    issue.message == "requirement \"d/r0\" is mandatory, so it cannot be made a setting"

private def expected (levels : List Core.Level) : Bool :=
  (levels.find? (· != Core.Level.none)).any
    ([.must, .mustNot, .required, .shall, .shallNot].contains ·)

#eval show IO Unit from do
  for child in Core.Level.all do
    for parent in Core.Level.all do
      for root in Core.Level.all do
        let levels := [child, parent, root]
        let want := expected levels
        unless coreMandatory levels == want && irMandatory levels == want do
          throw <| IO.userError <|
            s!"levels from the child up: {levels.map Core.Level.word}. expected {want}, " ++
            s!"core {coreMandatory levels}, IR {irMandatory levels}"

end Tests.Sources.Strength
