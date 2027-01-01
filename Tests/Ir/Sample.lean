import Saniwa.Ir.Types

namespace Tests.Ir

open Saniwa.Ir

private def named (n : String) : Ty := .named n
private def lockerId : Ty := named "LockerId"
private def courierId : Ty := named "CourierId"
private def pickupCode : Ty := named "PickupCode"
private def digestTy : Ty := named "Digest"
private def locker : Ty := named "Locker"
private def refusal : Ty := named "Refusal"
private def lockerMap : Ty := .map lockerId locker
private def labelResult : Ty := .result (named "Label") (named "LabelError")
private def storeResult : Ty := .result (named "ParcelStored") refusal
private def collectOutcome : Ty :=
  .outcome (named "ParcelCollected") refusal "CodeRejected" ["WrongCode"]

private def var (n : String) : Expr := .«local» n
private def st (n : String) : Expr := .state n
private def num (v : Int) : Expr := .int v
private def yes : Expr := .bool true
private def no : Expr := .bool false
private def op (o : BinOp) (a b : Expr) : Expr := .binary o a b
private def code (v : String) : Expr := .text "PickupCode" v
private def lockerNo (v : String) : Expr := .text "LockerId" v
private def courierNo (v : String) : Expr := .text "CourierId" v
private def get (type : String) (target : Expr) (n : String) : Expr := .field type target n
private def stateOf (target : Expr) : Expr := get "Locker" target "state"
private def expiryOf (target : Expr) : Expr := get "Locker" target "expiresAt"
private def lockerAt (id : Expr) : Expr := .mapGet (st "lockers") id
private def free : Expr := .variant "LockerState" "Free" none
private def holding (d : Expr) : Expr := .variant "LockerState" "Holding" (some d)
private def refused (n : String) : Expr := .variant "Refusal" n none
private def set1 (t : Ty) (x : Expr) : Expr := .setLit t [x]
private def noSet (t : Ty) : Expr := .setLit t []
private def call (fn : String) (args : List Expr) : Expr := .call fn args
private def digestOf (c : Expr) : Expr := .external "digest" [c]

private def arm (variant : String) (body : Expr) : Branch Expr :=
  { variant, binder := none, body }
private def bound (variant binder : String) (body : Expr) : Branch Expr :=
  { variant, binder := some binder, body }
private def case (variant : String) (steps : List Stmt) : Branch (List Stmt) :=
  { variant, binder := none, body := steps }
private def caseOf (variant binder : String) (steps : List Stmt) : Branch (List Stmt) :=
  { variant, binder := some binder, body := steps }

private def set (n : String) (v : Expr) : Named Expr := { name := n, value := v }

private def p (name : String) (ty : Ty) : Param := { name, ty }
private def fp (name : String) (ty : Ty) : FunctionParam := { name, ty, requires := none }

private def fn (name summary : String) (params : List FunctionParam) (returns : Ty)
    (body : Expr) : Function :=
  { name, summary, params, uses := [], returns, body, basis := none }

private def documents : List Document :=
  [{ id := "locker-handbook", title := "Parcel Locker Operator Handbook", version := "3",
     date := "2026-04-01", status := .standard, url := "https://example.org/locker-handbook",
     keywords := some
       { «section» := "1.2", statement := "are to be interpreted as described in RFC 2119" } },
   { id := "pickup-guide", title := "Courier Pickup Guide", version := "draft-02",
     date := "2026-09-01", status := .draft, url := "https://example.org/pickup-guide-02",
     keywords := none }]

private def actors : List Actor :=
  [{ name := "courier", title := "Courier" },
   { name := "recipient", title := "Recipient" },
   { name := "operator", title := "Locker operator" }]

private def requirements : List Requirement :=
  [{ id := "locker-handbook/code/single-use", title := "Reject a used pickup code",
     document := "locker-handbook", «section» := "4.1", level := .must, under := none,
     subject := .actor "operator", condition := "A pickup code is presented a second time",
     quote := "The operator MUST reject a pickup code that has been used", verified := true },
   { id := "locker-handbook/hold/late-collection", title := "Refuse a late collection",
     document := "locker-handbook", «section» := "4.3", level := .should, under := none,
     subject := .actor "operator", condition := "The hold period has ended",
     quote := "The operator SHOULD refuse to open the locker", verified := true },
   { id := "locker-handbook/hold/late-notice", title := "Tell the recipient why",
     document := "locker-handbook", «section» := "4.3", level := .none,
     under := some "locker-handbook/hold/late-collection", subject := .actor "recipient",
     condition := "A collection is refused", quote := "tell the recipient that the hold ended",
     verified := false },
   { id := "pickup-guide/deposit/label", title := "Read the parcel label",
     document := "pickup-guide", «section» := "2", level := .none, under := none,
     subject := .unspecified, condition := "A parcel is deposited",
     quote := "The label names the locker and the courier", verified := false }]

private def designDecisions : List DesignDecision :=
  [{ id := "locker/design/one-parcel", summary := "A locker holds at most one parcel",
     reason := "A pickup code opens one door",
     relates := ["locker-handbook/code/single-use"] }]

private def bases : List Basis :=
  [{ id := "locker/basis/single-use", title := "A pickup code works once",
     items := [.requirement "locker-handbook/code/single-use" .asRequired] },
   { id := "locker/basis/hold", title := "A parcel is held for a limited time",
     items := [.requirement "locker-handbook/hold/late-collection"
       (.«partial» "The model does not send notices")] },
   { id := "locker/basis/label", title := "A label names its locker",
     items := [.requirement "pickup-guide/deposit/label"
       (.stricter "An unreadable label is refused")] },
   { id := "locker/basis/occupancy", title := "One locker holds one parcel",
     items := [.decision "locker/design/one-parcel"] }]

private def identifier (name : String) : TypeDecl :=
  { name, shape := .identifier, missing := .text name "", basis := none }

private def enumeration (name first : String) (rest : List String) : TypeDecl :=
  { name, shape := .enum (first :: rest), missing := .variant name first none, basis := none }

private def types : List TypeDecl :=
  [identifier "LockerId",
   identifier "CourierId",
   identifier "Digest",
   { name := "PickupCode",
     shape := .text (some .base64url) (some { min := 6, max := 12 }) false,
     missing := code "", basis := some "locker/basis/single-use" },
   { name := "ReceiptUrl", shape := .text none none true, missing := .text "ReceiptUrl" "",
     basis := some "locker/basis/label" },
   { name := "LabelText",
     shape := .text (some .multilineText) (some { min := 1, max := 200 }) false,
     missing := .text "LabelText" "", basis := some "locker/basis/label" },
   { name := "Label", shape := .record [p "locker" lockerId, p "courier" courierId],
     missing := .record "Label" [set "locker" (lockerNo ""), set "courier" (courierNo "")],
     basis := none },
   enumeration "LabelError" "Unreadable" ["Unknown"],
   enumeration "Refusal" "NotStored" ["WrongCode", "Expired", "Occupied"],
   { name := "LockerState",
     shape := .union
       [{ name := "Free", payload := none }, { name := "Holding", payload := some digestTy },
        { name := "OutOfService", payload := none }],
     missing := free, basis := none },
   { name := "Locker",
     shape := .record
       [p "state" (named "LockerState"), p "expiresAt" .int, p "courier" (.option courierId)],
     missing := .record "Locker"
       [set "state" free, set "expiresAt" (num 0), set "courier" (.none courierId)],
     basis := none },
   { name := "Duration", shape := .duration, missing := .duration 0,
     basis := some "locker/basis/hold" }]

private def externals : List External :=
  [{ name := "digest", summary := "Computes the digest of a pickup code",
     params := [p "code" pickupCode], returns := digestTy,
     basis := "locker/basis/single-use" },
   { name := "readLabel", summary := "Splits a parcel label into its parts",
     params := [p "label" (named "LabelText")], returns := labelResult,
     basis := "locker/basis/label" }]

private def constants : List Constant :=
  [{ name := "holdDuration", ty := named "Duration", value := .duration 259200,
     basis := "locker/basis/hold" },
   { name := "couriers", ty := .set courierId, value := set1 courierId (courierNo "c-1"),
     basis := "locker/basis/label" },
   { name := "spareLockers", ty := lockerMap,
     value := .mapLit lockerId locker
       [{ key := lockerNo "spare",
          value := .record "Locker"
            [set "state" (.variant "LockerState" "OutOfService" none), set "expiresAt" (num 0),
             set "courier" (.none courierId)] }],
     basis := "locker/basis/occupancy" }]

private def choices : List Choices :=
  [{ name := "sampleCodes", ty := .set (.option pickupCode),
     value := .setLit (.option pickupCode) [.none pickupCode, .some (code "A1b2C3d4")],
     basis := none },
   { name := "sampleLockers", ty := .set lockerId,
     value := .setLit lockerId [lockerNo "L1", lockerNo "L2"],
     basis := some "locker/basis/occupancy" }]

private def parameters : List Parameter :=
  [{ name := "receiptBase", ty := named "ReceiptUrl",
     sample := some (.text "ReceiptUrl" "https://lockers.example/receipts"),
     checkedBy := some "receiptBaseAllowed", basis := some "locker/basis/label" },
   { name := "supportCourier", ty := courierId, sample := none, checkedBy := none,
     basis := none }]

private def settings : List Setting :=
  [{ name := "lateCollection",
     summary := "What happens when a recipient arrives after the hold ends",
     within := "locker-handbook/hold/late-collection", affects := ["courier", "recipient"],
     default := "refuse",
     options :=
       [{ name := "refuse", summary := "Keep the locker closed",
          stances :=
            [{ actor := "courier", text := "Finds that a spent code opens no locker.",
               evidence := .shownBy "usedCodesAreNotHeld" },
             { actor := "recipient", text := "Cannot collect a late parcel.",
               evidence := .shownBy "noLateCollection" }] },
        { name := "allow", summary := "Open the locker anyway",
          stances :=
            [{ actor := "courier", text := "Finds the locker free sooner.",
               evidence := .notModeled },
             { actor := "recipient", text := "Can still collect the parcel.",
               evidence := .notModeled }] }] }]

private def events : List Event :=
  [{ name := "ParcelStored",
     fields := [p "locker" lockerId, p "digest" digestTy, p "storedAt" .int], maker := "store" },
   { name := "ParcelCollected", fields := [p "locker" lockerId, p "collectedAt" .int],
     maker := "collect" },
   { name := "CodeRejected", fields := [p "locker" lockerId], maker := "collect" }]

private def state : List StateVar :=
  [{ name := "lockers", ty := lockerMap, initial := .mapLit lockerId locker [] },
   { name := "clock", ty := .int, initial := num 0 },
   { name := "usedCodes", ty := .set digestTy, initial := noSet digestTy },
   { name := "alerts", ty := .set lockerId, initial := noSet lockerId }]

private def isFree : Function :=
  { fn "isFree" "Reports whether the locker is free" [fp "locker" locker] .bool
      (.«match» (stateOf (var "locker")) (named "LockerState")
        [arm "Free" yes, bound "Holding" "held" no, arm "OutOfService" no])
    with basis := some "locker/basis/occupancy" }

private def store : Function :=
  fn "store" "Records a deposit"
    [{ name := "locker", ty := locker,
       requires := some
         { prop := .and (.holds (call "isFree" [var "locker"]))
             (.or (.compare .ge (expiryOf (var "locker")) (num 0))
               (.not (.compare .eq (expiryOf (var "locker")) (num 0)))),
           text := "isFree(locker) and (locker.expiresAt >= 0 or not locker.expiresAt = 0)" } },
     fp "id" lockerId, fp "digest" digestTy, fp "now" .int]
    storeResult
    (.«if» (op .lt (var "now") (num 0))
      (.err (refused "Expired") (named "ParcelStored") refusal)
      (.ok
        (.record "ParcelStored"
          [set "locker" (var "id"), set "digest" (var "digest"), set "storedAt" (var "now")])
        (named "ParcelStored") refusal))

private def failWith (error : String) : Expr :=
  .failed (refused error) (named "ParcelCollected") refusal "CodeRejected"

private def collect : Function :=
  { fn "collect" "Opens a locker for a pickup code"
      [fp "locker" locker, fp "id" lockerId, fp "code" pickupCode, fp "now" .int]
      collectOutcome
      (.«match» (stateOf (var "locker")) (named "LockerState")
        [bound "Holding" "held"
           (.«if» (op .eq (digestOf (var "code")) (var "held"))
             (.«if»
               (.marked "locker/basis/hold"
                 (op .or (op .le (var "now") (expiryOf (var "locker")))
                   (.«match» (.setting "lateCollection") (named "lateCollection")
                     [arm "refuse" no, arm "allow" yes])))
               (.outcomeOk
                 (.record "ParcelCollected"
                   [set "locker" (var "id"), set "collectedAt" (var "now")])
                 (named "ParcelCollected") refusal "CodeRejected")
               (failWith "Expired"))
             (.recorded (refused "WrongCode")
               (.record "CodeRejected" [set "locker" (var "id")])
               (named "ParcelCollected") refusal "CodeRejected")),
         arm "Free" (failWith "NotStored"),
         arm "OutOfService" (failWith "NotStored")])
    with uses := ["lateCollection"] }

private def functions : List Function :=
  [isFree,
   fn "receiptBaseAllowed" "Reports whether the receipt address is usable"
     [fp "url" (named "ReceiptUrl")] .bool
     (.not (op .eq (var "url") (.text "ReceiptUrl" ""))),
   { fn "holdEnd" "Computes when a hold ends" [fp "now" .int] .int
       (op .add (var "now") (.seconds (.const "holdDuration")))
     with basis := some "locker/basis/hold" },
   store,
   collect,
   fn "courierOf" "Returns the courier of the parcel" [fp "locker" locker] (.option courierId)
     (get "Locker" (var "locker") "courier"),
   fn "broughtBy" "Reports whether the courier brought the parcel"
     [fp "locker" locker, fp "courier" courierId] .bool
     (.«match» (call "courierOf" [var "locker"]) (.option courierId)
       [bound "Some" "holder" (op .eq (var "holder") (var "courier")), arm "None" no]),
   fn "labelLocker" "Returns the locker that a label names" [fp "label" (named "LabelText")]
     (.result lockerId (named "LabelError"))
     (.«match» (.external "readLabel" [var "label"]) labelResult
       [bound "ok" "parsed"
          (.ok (get "Label" (var "parsed") "locker") lockerId (named "LabelError")),
        bound "error" "failure" (.err (var "failure") lockerId (named "LabelError"))]),
   fn "labelAccepted" "Reports whether a label can be read" [fp "label" (named "LabelText")] .bool
     (.«match» (.external "readLabel" [var "label"]) labelResult
       [bound "ok" "parsed" yes, arm "Unreadable" no, arm "Unknown" no]),
   fn "codeListed" "Reports whether a code is one of the candidates"
     [fp "codes" (.set (.option pickupCode)), fp "code" pickupCode] .bool
     (.contains (var "codes") (.some (var "code"))),
   fn "known" "Reports whether every listed locker exists"
     [fp "lockers" lockerMap, fp "ids" (.set lockerId)] .bool
     (op .and
       (.quantify .«forall» (var "ids") "id" (.contains (.mapKeys (var "lockers")) (var "id")))
       (op .implies
         (.quantify .«exists» (var "ids") "other" (op .eq (var "other") (lockerNo "L1")))
         (op .gt (num 2) (num 1)))),
   fn "filled" "Returns the locker with a parcel in it"
     [fp "locker" locker, fp "digest" digestTy] locker
     (.«with» "Locker" (var "locker") [set "state" (holding (var "digest"))]),
   fn "withSpare" "Adds the spare locker to a set of lockers"
     [fp "lockers" lockerMap, fp "id" lockerId] lockerMap
     (.mapPut (var "lockers") (var "id") (.mapGet (.const "spareLockers") (var "id"))),
   fn "withSamples" "Adds the sample lockers" [fp "ids" (.set lockerId)] (.set lockerId)
     (.union (var "ids") (.choices "sampleLockers")),
   fn "isSupport" "Reports whether the courier handles support" [fp "courier" courierId] .bool
     (op .ge (.«if» (op .eq (var "courier") (.parameter "supportCourier")) (num 1) (num 0))
       (num 1))]

private def unchangedExcept (changed : String) : List String :=
  ["lockers", "clock", "usedCodes", "alerts"].filter (· != changed)

private def applications : List Application :=
  [{ event := "ParcelStored", binder := "stored",
     steps :=
       [.assign "lockers"
         (.mapPut (st "lockers") (get "ParcelStored" (var "stored") "locker")
           (.«with» "Locker" (lockerAt (get "ParcelStored" (var "stored") "locker"))
             [set "state" (holding (get "ParcelStored" (var "stored") "digest")),
              set "expiresAt" (call "holdEnd" [get "ParcelStored" (var "stored") "storedAt"])]))],
     unchanged := unchangedExcept "lockers" },
   { event := "ParcelCollected", binder := "collected",
     steps :=
       [.assign "lockers"
          (.mapPut (st "lockers") (get "ParcelCollected" (var "collected") "locker")
            (.«with» "Locker" (lockerAt (get "ParcelCollected" (var "collected") "locker"))
              [set "state" free])),
        .assign "usedCodes"
          (.«match» (stateOf (lockerAt (get "ParcelCollected" (var "collected") "locker")))
            (named "LockerState")
            [bound "Holding" "spent" (.union (st "usedCodes") (set1 digestTy (var "spent"))),
             arm "Free" (st "usedCodes"), arm "OutOfService" (st "usedCodes")])],
     unchanged := ["clock", "alerts"] },
   { event := "CodeRejected", binder := "rejected",
     steps :=
       [.assign "alerts"
          (.union (st "alerts") (set1 lockerId (get "CodeRejected" (var "rejected") "locker")))],
     unchanged := unchangedExcept "alerts" }]

private def addAlert (id : String) : Stmt :=
  .assign "alerts" (.union (st "alerts") (set1 lockerId (var id)))

private def findLocker : Bind := .letKey "locker" (st "lockers") (var "id")

private def transitions : List Transition :=
  [{ name := "deposit", params := [p "id" lockerId, p "digest" digestTy], binds := [findLocker],
     steps :=
       [.require (call "isFree" [var "locker"]),
        .«match» (call "store" [var "locker", var "id", var "digest", st "clock"]) storeResult
          [caseOf "ok" "stored" [.apply "ParcelStored" (var "stored")],
           caseOf "error" "failure" [.disabled]]],
     additional := none, usesHistory := true, uses := [] },
   { name := "handOver", params := [p "id" lockerId, p "code" pickupCode], binds := [findLocker],
     steps :=
       [.«match» (call "collect" [var "locker", var "id", var "code", st "clock"]) collectOutcome
          [caseOf "ok" "collected" [.apply "ParcelCollected" (var "collected")],
           caseOf "WrongCode" "rejected" [.apply "CodeRejected" (var "rejected")],
           case "Expired" [.also (var "id")],
           case "NotStored" [.disabled],
           case "Occupied" [.disabled]]],
     additional := some lockerId, usesHistory := true, uses := ["lateCollection"] },
   { name := "tick", params := [p "amount" .int], binds := [],
     steps :=
       [.require (op .gt (var "amount") (num 0)),
        .assign "clock" (op .add (st "clock") (var "amount"))],
     additional := none, usesHistory := false, uses := [] },
   { name := "release", params := [p "id" lockerId],
     binds := [.«let» "current" (lockerAt (var "id"))],
     steps :=
       [.assign "lockers"
          (.mapPut (st "lockers") (var "id")
            (.«with» "Locker" (var "current") [set "state" free])),
        .also (var "id")],
     additional := some lockerId, usesHistory := false, uses := [] },
   { name := "sweep", params := [p "id" lockerId], binds := [findLocker],
     steps :=
       [.«match» (stateOf (var "locker")) (named "LockerState")
          [caseOf "Holding" "held"
             [.require (op .lt (expiryOf (var "locker")) (st "clock")),
              .run "release" [var "id"]
                (some { binder := "expired", steps := [addAlert "expired"] })],
           case "Free" [.disabled],
           case "OutOfService" [.disabled]]],
     additional := none, usesHistory := false, uses := [] }]

private def pickLocker : Bind := .pick "id" (.mapKeys (st "lockers")) false

private def actions : List Action :=
  [{ name := "depositParcel", summary := "A courier deposits a parcel", attacker := false,
     binds :=
       [pickLocker, .pick "code" (set1 pickupCode (code "A1b2C3d4")) true,
        .«let» "digest" (digestOf (var "code"))],
     steps := [.run "deposit" [var "id", var "digest"] none],
     usesHistory := true, uses := [], response := none },
   { name := "collectParcel", summary := "A recipient enters a code", attacker := false,
     binds := [pickLocker, .pick "attempt" (.choices "sampleCodes") false],
     steps :=
       [.«match» (var "attempt") (.option pickupCode)
          [caseOf "Some" "code"
             [.run "handOver" [var "id", var "code"]
               (some { binder := "late", steps := [addAlert "late"] })],
           case "None" [.disabled]]],
     usesHistory := true, uses := ["lateCollection"], response := none },
   { name := "guessCode", summary := "An attacker guesses a code", attacker := true,
     binds := [pickLocker, .pick "guess" (set1 pickupCode (code "zzzzzzzz")) true],
     steps := [.run "handOver" [var "id", var "guess"] none],
     usesHistory := true, uses := ["lateCollection"], response := none },
   { name := "passTime", summary := "Time passes", attacker := false,
     binds := [.pick "amount" (.setLit .int [num 3600, num 259201]) false],
     steps := [.run "tick" [var "amount"] none],
     usesHistory := false, uses := [],
     response := some (.withoutResponse "Nobody sends a request") },
   { name := "collectExpired", summary := "The operator empties an expired locker",
     attacker := false, binds := [pickLocker], steps := [.run "sweep" [var "id"] none],
     usesHistory := false, uses := [], response := none }]

private def invariants : List Invariant :=
  [{ name := "usedCodesAreNotHeld", basis := "locker/basis/single-use",
     formula :=
       .quantify .«forall» (.mapKeys (st "lockers")) "id"
         (.«match» (stateOf (lockerAt (var "id"))) (named "LockerState")
           [bound "Holding" "held" (.not (.contains (st "usedCodes") (var "held"))),
            arm "Free" yes, arm "OutOfService" yes]),
     «when» := none, failsUnder := [] },
   { name := "noLateCollection", basis := "locker/basis/hold",
     formula :=
       .quantify .«forall» (.happened "ParcelCollected") "past"
         (op .le (get "ParcelCollected" (var "past") "collectedAt")
           (expiryOf (lockerAt (get "ParcelCollected" (var "past") "locker")))),
     «when» := some { setting := "lateCollection", option := "refuse" },
     failsUnder := [{ option := "allow", counterexample := "lateCollectionAllowed" }] }]

private def claims : List Claim :=
  [{ title := "An unreadable label names no locker", proof := .pending,
     variables := [p "label" (named "LabelText")],
     premise := .not (.holds (call "labelAccepted" [var "label"])),
     conclusion := .isError (call "labelLocker" [var "label"]) },
   { title := "An unknown locker cannot be opened", proof := .external,
     variables := [p "id" lockerId, p "code" pickupCode],
     premise := .not (.holds (.contains (.mapKeys (st "lockers")) (var "id"))),
     conclusion := .isDisabled "handOver" [var "id", var "code"] },
   { title := "A later deposit has a later end", proof := .pending,
     variables := [p "first" .int, p "second" .int],
     premise := .compare .lt (var "first") (var "second"),
     conclusion :=
       .and (.compare .lt (call "holdEnd" [var "first"]) (call "holdEnd" [var "second"]))
         (.or (.compare .gt (var "second") (var "first"))
           (.compare .le (var "second") (var "first"))) }]

private def counterexamples : List Counterexample :=
  [{ name := "lateCollectionAllowed",
     settings := [{ setting := "lateCollection", option := "allow" }],
     start :=
       [{ «variable» := "lockers",
          value := .mapLit lockerId locker
            [{ key := lockerNo "L1",
               value := .record "Locker"
                 [set "state" (holding (digestOf (code "A1b2C3d4"))), set "expiresAt" (num 0),
                  set "courier" (.some (courierNo "c-1"))] }] },
        { «variable» := "clock", value := num 1 }],
     steps :=
       [{ action := "collectParcel",
          args := [set "id" (lockerNo "L1"), set "attempt" (.some (code "A1b2C3d4"))] }] }]

def sample : Model :=
  { documents, actors, requirements, designDecisions, bases, types, externals, constants,
    choices, parameters, settings, events, state,
    groups := [{ name := "records", variables := ["lockers", "usedCodes"] }],
    history := ["ParcelStored", "ParcelCollected", "CodeRejected"],
    functions, applications, transitions, actions, invariants, claims, counterexamples }

end Tests.Ir
