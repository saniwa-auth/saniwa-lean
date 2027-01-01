import Saniwa.Syntax

transition inAlso
  also(alsoCopy)

transition inRunArgument
  run markLost(runCopy)

action inAdditionalUpdates
  "Passes later names"
  run inAlso() also (marked) {
    counts[alsoKey] := alsoValue }

transition inRuleMatch (copy : CopyId)
  match lateOption(copy)
    Some found => lost += found
    None => disabled

transition inMatchArm (copy : CopyId)
  match books[copy].heldBy
    Some holder => seen += armCopy
    None => disabled

transition outsideArmBinder (copy : CopyId)
  match books[copy].heldBy
    Some shadow => disabled
    None => readers += shadow

transition inWrittenKey (flag : Bool)
  counts[writtenKey] := writtenValue

transition inInsert (copy : CopyId)
  seen += insertedCopy
    when insertCondition(copy)

transition inRequire (copy : CopyId)
  require requiredBy(copy)
  clock := assignedTime

transition inLet (flag : Bool)
  let chosen = letCopy
  lost += chosen

action inPick
  "Picks a later choice"
  pick copy in pickedChoices
  generate ticket in generatedChoices
  let other = actionCopy
  require other = copy or ticket = copy
  lost += copy

attacker action inAttack
  "Passes a later name"
  run markLost(attackCopy)

transition inFieldUpdate (copy : CopyId)
  books[copy] := books[copy] with state : lateState

transition inRecordLiteral (copy : CopyId)
  books[copy] := Book { state : Shelved, heldBy : lateHolder }

rule inScrutinee (copy : CopyId) : Bool
  "Uses a later name"
  match lateScrutinee(copy)
    Some(found) => found = copy
    None => false

rule inExternalScrutinee (copy : CopyId) : Bool
  "Uses a later name"
  match lateReading(copy)
    ok(found) => found = copy
    Unreadable => false

rule inValueArm (book : Book) (copy : CopyId) : Bool
  "Uses a later name"
  match book.heldBy
    Some(holder) => valueArmCopy = copy
    None => false

rule outsideValueBinder (book : Book) (copy : CopyId) : Bool
  "Uses a later name"
  match book.heldBy
    Some(valueShadow) => false
    None => valueShadow = copy

rule outsideQuantifier (copy : CopyId) : Bool
  "Uses a later name"
  (for some bound in noCopies: bound = copy) and bound = copy

rule inQuantifierRange (copy : CopyId) : Bool
  "Uses a later name"
  for all each in rangeCopies: each = copy

rule inSomeRange (copy : CopyId) : Bool
  "Uses a later name"
  for some each in someCopies: each = copy

rule inQuantifierBody (copy : CopyId) : Bool
  "Uses a later name"
  for all each in noCopies: each = bodyCopy

rule inMapLiteral (counts : Map CopyId Int) : Bool
  "Uses a later name"
  counts = {mapKey => mapValue}

rule inMapRead (counts : Map CopyId Int) : Bool
  "Uses a later name"
  counts[readKey] = 0

rule inSetLiteral (copy : CopyId) : Bool
  "Uses a later name"
  copy in {itemCopy}

rule inMembership (copy : CopyId) : Bool
  "Uses a later name"
  copy in memberCopies and copy not in otherCopies

rule inMarked (copy : CopyId) : Bool
  "Uses a later name"
  (copy = markedCopy [orders/basis]) and true

rule inParentheses (copy : CopyId) : Bool
  "Uses a later name"
  (parenthesized) = copy

rule inCondition (book : Book where book.state = conditionState) : Bool
  "Has a condition on a later name"
  true

rule inIf (copy : CopyId) : Bool
  "Uses a later name"
  if ifCondition(copy) then thenCopy = copy else elseCopy = copy

rule inArithmetic (clock : Int) : Bool
  "Uses a later name"
  clock + arithmetic <= limit and clock + seconds(period) > limit

rule inDurationAdd (clock : Int) : Bool
  "Uses a later name"
  clock + addedPeriod >= clock

rule inIsSome (book : Book) : Bool
  "Uses a later name"
  book.heldBy is Some(holder) where holder = isReader

rule inIsCase (book : Book) : Bool
  "Uses a later name"
  book.state is Lent(loan) where loan = isLoan

rule inHappenedCase (mark : Mark) : Bool
  "Uses a later name"
  mark = happened(happenedValue)

rule inKeysCase (mark : Mark) : Bool
  "Uses a later name"
  mark = keys(keysValue)

rule inSomeCase (mark : Mark) : Bool
  "Uses a later name"
  mark = Some(someValue)

rule inProjection (copy : CopyId) : Bool
  "Uses a later name"
  projected.state = Shelved

rule inCallArgument (copy : CopyId) : Bool
  "Uses a later name"
  requiredBy(argumentCopy)

rule inExternalArgument (copy : CopyId) : Bool
  "Uses a later name"
  lateDigest(digestedCopy) = digestValue

rule inStringArgument (flag : Bool) : Bool
  "Uses a later name"
  takesLabel("abc")

rule inStringComparison (flag : Bool) : Bool
  "Uses a later name"
  "abc" = labelValue

rule inRequireSteps (copy : CopyId) (now : Int) : CopyId or LendError records Refused
  "Records a later value"
  require stepAllows(copy)
    else TooMany [orders/basis] record Refused { copy : copy, at : recordedTime }
  ok stepCopy

rule inParameterType (x : ParameterType) : Bool
  "Uses a later name"
  true

rule inResultType (flag : Bool) : Option ResultType
  "Uses a later name"
  None

rule inFailureType (flag : Bool) : Bool or FailureType
  "Names a later failure type"
  require flag
    else Refusal [orders/basis]
  ok flag

rule inContainerType (x : Set (Option ContainerType)) (y : Map KeyType ValueType) : Bool
  "Uses a later name"
  true

record InRecord
  field : FieldType

union InUnion
  Wraps(PayloadType)

transition inTransitionType (x : TransitionType)
  disabled

external inExternalType (x : ArgumentType) : ReturnType [orders/basis]
  "Names later types"

const inConstType : Set ConstType [orders/basis]
  {}

choices inChoicesType : Set ChoicesType
  {}

event InEventType { field : EventFieldType } from makeEvent

const inConstValue : CopyId [orders/basis]
  innerCopy

const inConstCall : Bool [orders/basis]
  valueRule(true)

choices inChoicesValue : Set CopyId
  {choiceCopy}

rule inStateType (world : StateType) (copy : StateType) : Bool
  "Uses a later name"
  world = copy

transition inStateRead (flag : Bool)
  require stateAfter = 0
  disabled

invariant inInvariant [orders/basis]
  for all each in lost:
    each in keys(books) or clock >= invariantTime or stateAfter = 0

invariant inHistory [orders/basis]
  for all refusal in happened(Refused):
    refusal.at >= historyTime

group inGroup = lost, seen

transition inApply (copy : CopyId) (now : Int)
  match inRequireSteps(copy, now)
    ok granted => seen += granted
    TooMany refusal => apply refusal

on Refused (refusal)
  lost += refusal.copy
  clock := handlerTime
  unchanged untouched, stateAfter

claim "A later constant"
  premise true
  conclusion claimCopy = claimCopy
  proof pending

claim "A later constant as an argument"
  premise true
  conclusion requiredBy(claimArgument)
  proof pending

claim "A later constant as a key"
  premise true
  conclusion counts[claimKey] = 0
  proof pending

claim "A later state variable as an argument"
  premise true
  conclusion takesNumber(stateAfter) and takesNumber(free)
  proof pending

claim "A later rule that fails"
  premise true
  conclusion claimRule(free) is error
  proof pending

claim "A later transition"
  premise true
  conclusion claimTransition(free) is disabled
  proof pending

claim "A later external function"
  premise claimDigest(free) = free
  conclusion true
  proof pending

identifier CopyId

identifier ReaderId

identifier LoanId

union BookState
  Shelved
  Lent(LoanId)

record Book
  state : BookState
  heldBy : Option ReaderId

union Mark
  happened(Int)
  keys(CopyId)
  Some(CopyId)

enum LendError
  TooMany

enum ReadError
  Unreadable

duration Duration [orders/basis]

const noCopies : Set CopyId [orders/basis]
  {}

basis orders/basis
  "The library sets its own defaults"
  decision orders/design/default

state
  books : Map CopyId Book = initialBooks
  lost : Set CopyId = {}
  seen : Set CopyId = initialSeen
  counts : Map CopyId Int = {initialKey => initialCount}
  readers : Set ReaderId = initialReaders(true)
  clock : Int = 0
  stateAfter : Int = 0

const initialBooks : Map CopyId Book [orders/basis]
  {}

choices initialSeen : Set CopyId
  {}

const initialKey : CopyId [orders/basis]
  "initialKey"

const initialCount : Int [orders/basis]
  14

rule initialReaders (flag : Bool) : Set ReaderId
  "Is declared last"
  {}

const alsoCopy : CopyId [orders/basis]
  "alsoCopy"

const runCopy : CopyId [orders/basis]
  "runCopy"

const alsoKey : CopyId [orders/basis]
  "alsoKey"

const alsoValue : Int [orders/basis]
  1

rule lateOption (copy : CopyId) : Option CopyId
  "Is declared last"
  Some(copy)

const armCopy : CopyId [orders/basis]
  "armCopy"

const shadow : ReaderId [orders/basis]
  "shadow"

const writtenKey : CopyId [orders/basis]
  "writtenKey"

const writtenValue : Int [orders/basis]
  2

const insertedCopy : CopyId [orders/basis]
  "insertedCopy"

rule insertCondition (copy : CopyId) : Bool
  "Is declared last"
  true

rule requiredBy (copy : CopyId) : Bool
  "Is declared last"
  true

const assignedTime : Int [orders/basis]
  3

const letCopy : CopyId [orders/basis]
  "letCopy"

choices pickedChoices : Set CopyId
  {}

choices generatedChoices : Set CopyId
  {}

const actionCopy : CopyId [orders/basis]
  "actionCopy"

const attackCopy : CopyId [orders/basis]
  "attackCopy"

const lateState : BookState [orders/basis]
  Shelved

const lateHolder : Option ReaderId [orders/basis]
  None

rule lateScrutinee (copy : CopyId) : Option CopyId
  "Is declared last"
  Some(copy)

external lateReading (copy : CopyId) : CopyId or ReadError [orders/basis]
  "Reads a copy"

const valueArmCopy : CopyId [orders/basis]
  "valueArmCopy"

const valueShadow : CopyId [orders/basis]
  "valueShadow"

const bound : CopyId [orders/basis]
  "bound"

const rangeCopies : Set CopyId [orders/basis]
  {}

const someCopies : Set CopyId [orders/basis]
  {}

const bodyCopy : CopyId [orders/basis]
  "bodyCopy"

const mapKey : CopyId [orders/basis]
  "mapKey"

const mapValue : Int [orders/basis]
  4

const readKey : CopyId [orders/basis]
  "readKey"

const itemCopy : CopyId [orders/basis]
  "itemCopy"

const memberCopies : Set CopyId [orders/basis]
  {}

const otherCopies : Set CopyId [orders/basis]
  {}

const markedCopy : CopyId [orders/basis]
  "markedCopy"

const parenthesized : CopyId [orders/basis]
  "parenthesized"

const conditionState : BookState [orders/basis]
  Shelved

rule ifCondition (copy : CopyId) : Bool
  "Is declared last"
  true

const thenCopy : CopyId [orders/basis]
  "thenCopy"

const elseCopy : CopyId [orders/basis]
  "elseCopy"

const arithmetic : Int [orders/basis]
  5

const limit : Int [orders/basis]
  6

const period : Duration [orders/basis]
  Duration(7)

const addedPeriod : Duration [orders/basis]
  Duration(8)

const isReader : ReaderId [orders/basis]
  "isReader"

const isLoan : LoanId [orders/basis]
  "isLoan"

const happenedValue : Int [orders/basis]
  9

const keysValue : CopyId [orders/basis]
  "keysValue"

const someValue : CopyId [orders/basis]
  "someValue"

const projected : Book [orders/basis]
  Book { state : Shelved, heldBy : None }

const argumentCopy : CopyId [orders/basis]
  "argumentCopy"

external lateDigest (copy : CopyId) : CopyId [orders/basis]
  "Digests a copy"

const digestedCopy : CopyId [orders/basis]
  "digestedCopy"

const digestValue : CopyId [orders/basis]
  "digestValue"

rule takesLabel (label : Label) : Bool
  "Is declared last"
  true

text Label [orders/basis]
  length 1..8

const labelValue : Label2 [orders/basis]
  "abc"

identifier Label2

rule stepAllows (copy : CopyId) : Bool
  "Is declared last"
  true

const recordedTime : Int [orders/basis]
  10

const stepCopy : CopyId [orders/basis]
  "stepCopy"

identifier ParameterType

identifier ResultType

enum FailureType
  Refusal

identifier ContainerType

identifier KeyType

identifier ValueType

identifier FieldType

identifier PayloadType

identifier TransitionType

identifier ArgumentType

identifier ReturnType

identifier ConstType

identifier ChoicesType

identifier EventFieldType

rule makeEvent (x : EventFieldType) : InEventType
  "Is declared last"
  InEventType { field : x }

const innerCopy : CopyId [orders/basis]
  "innerCopy"

rule valueRule (flag : Bool) : Bool
  "Is declared last"
  flag

const choiceCopy : CopyId [orders/basis]
  "choiceCopy"

identifier StateType

const invariantTime : Int [orders/basis]
  11

const historyTime : Int [orders/basis]
  12

const handlerTime : Int [orders/basis]
  13

group untouched = books, seen, counts, readers

history Refused

event Refused { copy : CopyId, at : Int } from inRequireSteps

transition markLost (copy : CopyId)
  lost += copy

const claimCopy : CopyId [orders/basis]
  "claimCopy"

const claimArgument : CopyId [orders/basis]
  "claimArgument"

const claimKey : CopyId [orders/basis]
  "claimKey"

rule takesNumber (n : Int) : Bool
  "Is declared last"
  true

rule claimRule (flag : Bool) : Bool or LendError
  "Is declared last"
  require flag
    else TooMany [orders/basis]
  ok flag

transition claimTransition (copy : CopyId)
  lost += copy

external claimDigest (copy : CopyId) : CopyId [orders/basis]
  "Digests a copy"
