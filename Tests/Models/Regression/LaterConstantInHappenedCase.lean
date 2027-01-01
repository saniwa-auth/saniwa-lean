import Saniwa.Syntax

union Incident
  happened(Int)
  nothing

rule isFirstDay (incident : Incident) : Bool
  "Reports whether the incident happened on the first day"
  incident = happened(firstDay)

const firstDay : Int [catalogue/default]
  1

basis catalogue/default
  "Days are counted from one"
  decision catalogue/design/default
