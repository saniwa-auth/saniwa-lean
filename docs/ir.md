# The saniwa intermediate representation

## Purpose

The intermediate representation (IR) is a JSON document that describes one model. A model is a state machine together with the sources that justify its behavior. A reader can implement a code generator or a checker from this page without reading Lean.

The Lean types in `Saniwa/Ir/Types.lean` are the normative definition of the shape. `Saniwa/Ir/Json.lean` writes and reads the JSON. `Saniwa/Ir/Validate.lean` checks references, document dates, and the values of string literals.

## Status

The `format` key is always `"saniwa.ir"`. The `version` key is `0` while the format is incomplete. A version `0` document can change shape without a new version number.

## Writing a model

The command `#saniwa_model` writes one document for the declarations above it, including the declarations of imported modules. Put the command at the end of the file. Only declarations in the syntax of saniwa-lean are part of the model. A definition in ordinary Lean, such as a `structure`, is not.

```text
import Saniwa.Load

load_model "Lending.lean"

#saniwa_model "lending.json"
```

The `parameters`, `settings`, and `counterexamples` arrays are empty, because a model cannot declare these yet. The bases are sorted by ID. The other arrays keep the order in which saniwa processes the declarations. A local name that a declaration uses twice gets a suffix such as `_2`.

Before it writes the file, the command reads the text back and runs the reference check. An error from these two steps is a defect of saniwa and not of your model, and the message says so.

The command writes nothing, and names each declaration and the reason, in the following cases.

- A declaration refers to a type, a constant, an external function, or `World` that is written in Lean.
- A declaration names the type `Duration`, and the model has no `duration` declaration.
- A basis or a design decision refers to an ID that has no `requirement` or `design_decision` declaration. `register_requirement_ids` and `register_decision_ids` do not declare an ID.
- A non-empty string is a value of a text type with the condition `uri`. saniwa cannot check the URI syntax.
- A map literal has keys that may be equal. The command accepts two keys only when it can tell that they differ. It compares literal values, constants, cases, record fields, sets, and maps. It does not evaluate calls or operators.
- `m[k]` reads a map of events outside a `let` statement, because an event has no missing value.
- A text type has a length bound above `9007199254740991`.
- A type and an event have the same name.

The command also writes nothing in the following cases.

- The file has a syntax error above the command. A misspelled first word of a declaration is such an error.
- An earlier declaration or `load_model` has an error.
- A declaration is still waiting for another one.
- Two modules declare the same name.

The check for syntax errors has two known problems. Both need syntax that the file itself defines with `local` or `scoped`, or with a command such as `syntax` or `macro`.

- The command can miss a declaration that Lean skipped. This happens when the declaration uses the syntax before it is available, and the next command makes it available. Lean still reports the syntax error. Do not use the JSON of a file for which Lean reports an error.
- The command can refuse a correct file. This happens when a command contains `#guard_msgs` and uses local syntax, and the next command ends the scope of that syntax.
- A mark refers to a basis that is not declared.

A custom elaborator can run the command from inside a term. saniwa then does not receive the syntax errors that Lean found, so it parses the file above again. This can refuse a correct file that uses local or scoped syntax. Write the command directly in the file to avoid this.

## Reading a document

A reader must be strict. A reader must reject a document in each of the following cases, and should report the location of the problem.

- The text is not JSON, or an object has the same key twice.
- The `format` or `version` value is not supported.
- An object has a key that this page does not define for it.
- An object lacks a required key.
- A `kind`, `op`, or other enumerated string has an unknown value.
- A value has the wrong JSON type. `null` is never a valid value.
- An integer has a fraction, or its magnitude exceeds `9007199254740991`.

The Lean reader reports a location as a path such as `$.functions[0].body.left`, and it stops at the first reading error. The reference check in `Validate.lean` is a separate step. It checks references, document dates, and the values of string literals, and it returns every error that it finds. A reader must run both steps before it relies on a document.

## How a model behaves

### Parts of a model

- The state is a set of named variables. Each variable has an initial value.
- An action is one step of the system. Actions are the only entry points.
- A transition is a named change of state that actions and other transitions run.
- A function is a pure computation. A function reads no state.
- An external is a pure function whose implementation is outside the model. The same arguments always give the same result.
- An event is a record of something that happened. Only one function can create a given event.
- The history keeps the events that transitions have applied.
- An invariant is a condition that holds in every reachable state.

The initial state gives every state variable its `initial` value, and the initial history is empty.

### Actions and transitions

An action first evaluates its `binds` in order, and then executes its `steps` in order. A transition does the same after it receives its parameters.

Every read of a state variable returns the value from before the operation. An assignment does not change what a later statement reads. All assignments take effect together when the operation happens.

A state variable that no statement assigns keeps its value. A producer must assign each state variable at most once on each path. This rule counts the assignments of a transition that `run` invokes and of its additional updates.

### When an operation does not happen

An operation either happens completely or does not happen. An operation that does not happen changes neither the state nor the history, and it has no partial effect. An operation does not happen in each of the following cases.

- A `require` statement has a false condition.
- Execution reaches a `disabled` statement.
- A `letKey` binding reads a key that the map does not contain.
- A `pick` binding receives a value that is not in its `from` set.
- A transition that `run` invokes does not happen.
- The additional updates of a `run` statement do not happen.

"Does not happen" is not an error value. A failure that a caller must observe is a value of a `result` or `outcome` type.

### Missing map keys

A map can lack a key. The IR has two different reads.

- The `mapGet` expression is total. When the key is absent, it returns the missing value of the value type.
- The `letKey` binding is partial. When the key is absent, the operation does not happen.

A `let` binding whose value is a `mapGet` expression uses the total read.

The missing value of a declared type is its `missing` expression. The `missing` expression of an identifier type or a text type is the `text` literal of that type with an empty value.

The empty string stands for "no value". A `text` literal with an empty value is exempt from the `charset`, `length`, and `uri` restrictions of its type. A value that an implementation receives from outside is not exempt, even when it is empty. An empty string from outside is therefore invalid for a type whose minimum length is at least 1, and for a type with `uri` set to `true`.

The missing values of the built-in types are as follows.

- `int` gives `0`.
- `bool` gives `false`.
- `option` gives `none`.
- `set` and `map` give the empty collection.

An event, a `result` value, an `outcome` value, and a value of a setting type have no missing value. A producer must not use `mapGet` on a map whose values have one of these types. A transition or an action reads such a map with `letKey`. Other declarations have no bindings, so they cannot read a value of such a map.

### History

The top-level `history` array names the event types that the history keeps. The history holds one set of events for each of these types.

Creating an event value does not change the history. Only the `apply` statement changes it. An `apply` statement does two things.

1. It executes the application of the event, which updates the state.
2. It adds the event to the set for its event type.

Two events are equal when all their fields are equal. Adding an event that equals a stored event leaves the set unchanged. The `happened` expression returns the set for one event type.

An `apply` statement is the last statement on its path. No other statement on that path assigns a state variable or executes `also`. A transition or an action with `usesHistory` set to `true` takes the history as an input and returns it as an output.

### Parameters with conditions

A function parameter can have a `requires` condition. The condition is a precondition of the call. It is not a branch, and the function body does not test it.

- Every `call` inside the IR satisfies the conditions of the callee. The producer proved this before it wrote the document. A generator needs no runtime check for an internal call.
- A generator that exposes a function to outside callers must check the condition, and must reject a call that does not satisfy it.

The `text` key holds the source text of the condition for messages.

### Settings and parameters

A setting is a choice that each deployment makes between named options. The `default` option applies when a deployment omits the choice. Nothing else in the model uses the default: functions, invariants, claims, and counterexamples never assume it.

Only a function reads a setting, through a `setting` expression. The `uses` array of a function, a transition, or an action lists every setting that it needs, including the settings of everything it calls or runs. A `call` or a `run` does not list settings as arguments. The caller passes its current values on.

A parameter is a value that each deployment supplies. The model knows nothing about it except its type and the optional `checkedBy` function, which must return `true` for the supplied value. The `sample` key is an example and is not a default.

## Top-level object

The document has `format`, `version`, and the following arrays. Every array is required, and an array can be empty.

- Sources: `documents`, `actors`, `requirements`, `designDecisions`, `bases`
- Vocabulary: `types`, `externals`, `constants`, `choices`, `parameters`, `settings`
- Storage: `events`, `state`, `groups`, `history`
- Behavior: `functions`, `applications`, `transitions`, `actions`
- Properties: `invariants`, `claims`, `counterexamples`

The following notation describes objects. `T` stands for a type, `E` for an expression, `S` for a statement, `P` for a proposition, and `[X]` for an array of `X`. A key that ends in `?` can be absent.

## Keys that can be absent

Only the following keys can be absent. Every other key is required.

- `keywords` of a document: the document declares no requirement keywords. Every requirement of the document has the level `none`.
- `under` of a requirement: the requirement has no parent, so its own `level` is its strength.
- `charset` of a text type: the type restricts no characters.
- `length` of a text type: the type restricts no length.
- `basis` of a type, a set of choices, a parameter, or a function: the model records no basis for the declaration.
- `payload` of a union case: the case carries no value.
- `payload` of a `variant` expression: the case carries no value.
- `sample` of a parameter: the model gives no example.
- `checkedBy` of a parameter: the model places no condition on the value.
- `requires` of a function parameter: the parameter has no condition.
- `binder` of a match branch: the branch does not bind the value of the case.
- `additional` of a transition: the transition accepts no additional updates.
- `additional` of a `run` statement: the caller supplies no additional updates, and each `also` of the callee changes nothing.
- `response` of an action: the model makes no statement about the response. Absence does not mean that the action sends nothing.
- `when` of an invariant: the invariant holds under every option of every setting.

## Types

A type is one of the following objects.

- `{"kind":"bool"}`
- `{"kind":"int"}`: a mathematical integer. A generator must not let arithmetic overflow silently.
- `{"kind":"named","name":String}`: a declared type, an event, or a setting. The values of a setting type are the names of its options.
- `{"kind":"set","elem":T}`: an unordered collection without duplicates.
- `{"kind":"option","inner":T}`: either no value or one value of `T`.
- `{"kind":"result","ok":T,"err":T}`: either a success value or an error value.
- `{"kind":"map","key":T,"value":T}`: at most one value for each key.
- `{"kind":"outcome","ok":T,"err":T,"recorded":String,"failures":[String]}`: a result that can also record an event.

An outcome is a success value, a plain failure, or a recorded failure. A recorded failure carries an error and an event of the type that `recorded` names. The `failures` array names the error cases that always come with an event. The other error cases never do.

### Equality

Values are equal when their structure is equal. Two sets are equal when they have the same members. Two maps are equal when they have the same keys and equal values under each key.

## Expressions

Expressions have no side effects, so the order of evaluation does not matter.

### References

Each kind of name has its own expression, so a reader never has to guess what a name refers to.

- `{"kind":"local","name":String}`: a parameter, a binding, a quantified variable, or a branch binder.
- `{"kind":"state","name":String}`: a state variable, read before the operation.
- `{"kind":"const","name":String}`: a constant.
- `{"kind":"parameter","name":String}`: a deployment parameter.
- `{"kind":"choices","name":String}`: a set of candidate values.
- `{"kind":"setting","name":String}`: the option that the deployment chose.

### Literals

- `{"kind":"bool","value":Boolean}`
- `{"kind":"int","value":Integer}`
- `{"kind":"text","type":String,"value":String}`: a value of the identifier type or text type that `type` names.
- `{"kind":"duration","seconds":Integer}`: a non-negative duration.
- `{"kind":"setLit","elem":T,"items":[E]}`: the set of the items. Equal items appear once.
- `{"kind":"mapLit","key":T,"value":T,"entries":[{"key":E,"value":E}]}`: a map with these entries. A producer must not write two entries with equal keys.

### Option, result, and outcome values

- `{"kind":"none","inner":T}`
- `{"kind":"some","value":E}`
- `{"kind":"ok","value":E,"okTy":T,"errTy":T}`
- `{"kind":"err","value":E,"okTy":T,"errTy":T}`
- `{"kind":"outcomeOk","value":E,"okTy":T,"errTy":T,"recordedTy":String}`
- `{"kind":"failed","error":E,"okTy":T,"errTy":T,"recordedTy":String}`
- `{"kind":"recorded","error":E,"event":E,"okTy":T,"errTy":T,"recordedTy":String}`

The `recordedTy` key names the event type of the outcome.

### Enumerations, unions, records, and events

- `{"kind":"variant","type":String,"name":String,"payload"?:E}`: a case of an enum, a union, or a setting.
- `{"kind":"record","type":String,"fields":[{"name":String,"value":E}]}`: a record or an event. Every field appears exactly once. Only the `maker` function of an event can write a record of that event.
- `{"kind":"field","type":String,"target":E,"name":String}`: a field of a record or an event. The `type` key names the type of `target`.
- `{"kind":"with","type":String,"target":E,"updates":[{"name":String,"value":E}]}`: a copy of a record with some fields replaced. Events cannot be copied this way.

### Collections

- `{"kind":"mapGet","map":E,"key":E}`: the value under the key, or the missing value of the value type.
- `{"kind":"mapPut","map":E,"key":E,"value":E}`: a copy of the map with the key set to the value.
- `{"kind":"mapKeys","map":E}`: the set of keys.
- `{"kind":"contains","set":E,"item":E}`: whether the set has the item.
- `{"kind":"union","left":E,"right":E}`: the union of two sets.
- `{"kind":"happened","event":String}`: the set of applied events of one type. Only an invariant uses it.

### Operators

- `{"kind":"not","operand":E}`
- `{"kind":"binary","op":String,"left":E,"right":E}`
  - `and`, `or`, and `implies` take two Booleans. `implies` is false only when `left` is true and `right` is false.
  - `eq` takes two values of the same type.
  - `lt`, `le`, `gt`, and `ge` compare two integers.
  - `add` adds two integers.
- `{"kind":"seconds","value":E}`: the number of seconds in a duration, as an integer.
- `{"kind":"if","cond":E,"whenTrue":E,"whenFalse":E}`

### Quantifiers

`{"kind":"quantify","op":String,"set":E,"param":String,"body":E}` binds `param` to each member of `set` and evaluates `body`.

- `forall` is true when `body` is true for every member. It is true for an empty set.
- `exists` is true when `body` is true for at least one member. It is false for an empty set.

### Match

`{"kind":"match","scrutinee":E,"scrutineeTy":T,"branches":[{"variant":String,"binder"?:String,"body":E}]}` selects the branch of the case that `scrutinee` has. The branches cover every case exactly once. The `binder` key names the value of the case.

The case names depend on `scrutineeTy`.

- `option`: `Some`, which carries the value, and `None`.
- An enum, a union, or a setting: the names of its cases or options.
- `result`, whole form: `ok` carries the success value, and `error` carries the error value.
- `result`, flat form: `ok`, and one branch for each case of the error type. A branch carries the payload of the case, if the case has one.
- `outcome`: `ok`, and one branch for each case of the error type. The branch of a case in `failures` carries the recorded event. The branch of any other failure case carries the payload of the case, if the case has one.

A `result` match has the whole form when a branch is named `error`, or when the error type has no cases. Otherwise it has the flat form. The error type of a matched result therefore has no case named `ok` or `error`.

### Calls and marks

- `{"kind":"call","fn":String,"args":[E]}`: a call of a declared function.
- `{"kind":"external","name":String,"args":[E]}`: a call of an external.
- `{"kind":"marked","basis":String,"body":E}`: the value of `body`. The mark records which basis justifies this part and does not change behavior.

## Bindings

- `{"kind":"let","name":String,"value":E}` names a value.
- `{"kind":"letKey","name":String,"map":E,"key":E}` names the value under a key. The operation does not happen when the key is absent.
- `{"kind":"pick","name":String,"from":E,"generated":Boolean}` is an input of an action. The operation does not happen when the input is not in `from`. When `generated` is `true`, the implementation creates the value itself. When it is `false`, the value comes from outside.

Only actions use `pick`. The inputs of an action are its `pick` bindings in the order of `binds`.

## Statements

- `{"kind":"require","cond":E}`: continue only when the condition is true.
- `{"kind":"assign","variable":String,"value":E}`: set a state variable.
- `{"kind":"also","value":E}`: run the additional updates of the caller with this value.
- `{"kind":"disabled"}`: the operation does not happen.
- `{"kind":"apply","event":String,"value":E}`: apply an event and add it to the history.
- `{"kind":"match","scrutinee":E,"scrutineeTy":T,"branches":[{"variant":String,"binder"?:String,"steps":[S]}]}`: execute the steps of one case. The case names follow the rules for the `match` expression.
- `{"kind":"run","transition":String,"args":[E],"additional"?:{"binder":String,"steps":[S]}}`: run a transition.

### Running a transition

A `run` statement executes the binds and steps of the callee as part of the same operation. The parameters of the callee receive the values of `args` in order. The callee reads the same state from before the operation.

When the callee executes `also`, the caller executes `additional.steps` with `additional.binder` set to the value. These steps see the locals of the caller, and they do not see the locals of the callee. Local names are unique only within one declaration, so a generator that inlines a callee must rename its locals.

A producer writes `run` as the last statement on its path, with no assignment and no `also` before it. Additional updates contain no `run`, `apply`, or `also`.

## Propositions

Claims and `requires` conditions use propositions.

- `{"kind":"not","operand":P}`
- `{"kind":"and","left":P,"right":P}`
- `{"kind":"or","left":P,"right":P}`
- `{"kind":"compare","op":String,"left":E,"right":E}`: `op` is `eq`, `lt`, `le`, `gt`, or `ge`.
- `{"kind":"isError","value":E}`: the result is an error.
- `{"kind":"isDisabled","transition":String,"args":[E]}`: the transition does not happen with these arguments, for every history and for all additional updates. Only a claim uses it.
- `{"kind":"holds","value":E}`: the Boolean expression is true.

## Declarations

### Documents, actors, requirements, and design decisions

- Document: `{"id":String,"title":String,"version":String,"date":String,"status":String,"url":String,"keywords"?:{"section":String,"statement":String}}`. `date` is a `full-date` of RFC 3339, in the form `YYYY-MM-DD`, and it names a day that exists. `status` is `standard` for a published standard and `draft` for a draft. The version of a draft includes its draft number. `keywords` locates and quotes the text that defines the requirement keywords.
- Actor: `{"name":String,"title":String}`.
- Requirement: `{"id":String,"title":String,"document":String,"section":String,"level":String,"under"?:String,"subject":Subject,"condition":String,"quote":String,"verified":Boolean}`. The ID starts with the document ID and `/`. `verified` states whether the quote was compared with the document.
- Design decision: `{"id":String,"summary":String,"reason":String,"relates":[String]}`. `relates` lists requirement IDs.

A subject is `{"kind":"unspecified"}` or `{"kind":"actor","name":String}`.

A level is `MUST`, `MUST NOT`, `REQUIRED`, `SHALL`, `SHALL NOT`, `SHOULD`, `SHOULD NOT`, `RECOMMENDED`, `NOT RECOMMENDED`, `MAY`, `OPTIONAL`, or `none`. `under` names a parent requirement of the same document. The strength of a requirement is its own `level` when that level is not `none`. When the level is `none`, the strength is the first level other than `none` up the `under` chain, and it is `none` when the chain has no such level. A requirement is mandatory when its strength is `MUST`, `MUST NOT`, `REQUIRED`, `SHALL`, or `SHALL NOT`.

### Bases

A basis is `{"id":String,"title":String,"items":[Item]}`. Declarations and marks refer to a basis by its ID. An item is one of the following objects.

- `{"kind":"requirement","id":String,"treatment":Treatment}`
- `{"kind":"decision","id":String}`: a design decision.

A treatment states how the model follows a requirement.

- `{"kind":"asRequired"}`
- `{"kind":"partial","reason":String}`
- `{"kind":"stricter","reason":String}`

### Types

A type declaration has `kind`, `name`, `missing`, and `basis?`. The other keys depend on `kind`.

- `identifier`: an opaque string value.
- `text`: a string with restrictions. It has `uri`, `charset?`, and `length?`. `uri` states whether the value must be a URI. `length` is `{"min":Integer,"max":Integer}`, and both bounds are inclusive.
- `enum`: `cases` is an array of names.
- `union`: `cases` is `[{"name":String,"payload"?:T}]`.
- `record`: `fields` is `[{"name":String,"ty":T}]`.
- `duration`: a non-negative number of seconds.

A `charset` is one of the following values. A value satisfies a charset when every character of the value belongs to it.

- `base64url`: the URL-safe alphabet of RFC 4648, section 5. The padding character `=` does not belong to it.
- `unreserved`: the unreserved characters of RFC 3986.
- `ascii`: the printable ASCII characters from U+0020 to U+007E, including the space.
- `text`: every Unicode scalar value except the control characters U+0000 to U+001F and U+007F to U+009F.
- `multilineText`: the characters of `text`, and also TAB (U+0009), LF (U+000A), and CR (U+000D).

A `length` counts the Unicode scalar values of a value, as `String.length` does in Lean. It does not count UTF-16 code units or bytes. A reader must not normalize a value before it checks the value.

A value of a type with `uri` set to `true` follows the `URI` syntax rule of RFC 3986, section 3. The scheme is required, so a relative reference is not a valid value. The syntax allows a fragment. A model states any further restriction, such as a ban on fragments, in its own rules.

The `charset`, `length`, and `uri` restrictions do not apply to a `text` literal with an empty value. They do apply to an empty string that an implementation receives from outside, as [Missing map keys](#missing-map-keys) describes.

### Externals, constants, choices, and parameters

- External: `{"name":String,"summary":String,"params":[{"name":String,"ty":T}],"returns":T,"basis":String}`.
- Constant: `{"name":String,"ty":T,"value":E,"basis":String}`.
- Choices: `{"name":String,"ty":T,"value":E,"basis"?:String}`. Choices list candidate values for `pick`, so that a checker or a test has a finite set. They are not deployment values.
- Parameter: `{"name":String,"ty":T,"sample"?:E,"checkedBy"?:String,"basis"?:String}`.

The values of constants, choices, samples, missing values, initial values, and counterexamples are closed. A closed expression reads no state, no setting, no history, and no outer local.

### Settings

A setting is `{"name":String,"summary":String,"within":String,"affects":[String],"default":String,"options":[Option]}`.

- `within` names the requirement that permits the choice. The requirement is not mandatory.
- `affects` lists the actors that the choice affects.
- An option is `{"name":String,"summary":String,"stances":[Stance]}`. A setting has at least two options.
- A stance is `{"actor":String,"text":String,"evidence":Evidence}`. Every option has exactly one stance for each actor in `affects`.

Evidence is one of the following objects.

- `{"kind":"notModeled"}`: the model does not show the statement.
- `{"kind":"shownBy","invariant":String}`: the invariant shows the statement. The invariant has no `when`, or its `when` names this option.

### Events, state, groups, and history

- Event: `{"name":String,"fields":[{"name":String,"ty":T}],"maker":String}`. `maker` names the only function that creates this event.
- State variable: `{"name":String,"ty":T,"initial":E}`.
- Group: `{"name":String,"variables":[String]}`. A group names several state variables. It has no effect on behavior.
- History: an array of event names.

### Functions

A function is `{"name":String,"summary":String,"params":[Param],"uses":[String],"returns":T,"body":E,"basis"?:String}`. A parameter is `{"name":String,"ty":T,"requires"?:{"prop":P,"text":String}}`. A `requires` condition can refer to every parameter of the function.

### Applications

An application is `{"event":String,"binder":String,"steps":[S],"unchanged":[String]}`. It states how one event changes the state. The `binder` names the event. The steps are `assign` statements only, so an application always happens. Every state variable is either assigned or listed in `unchanged`.

An application cannot depend on a setting, neither directly nor through a function that it calls. An application can read a deployment parameter. The event, the state, and the deployment parameters therefore decide the result of an application. A producer puts a value that varies with a setting into a field of the event.

### Transitions

A transition is `{"name":String,"params":[{"name":String,"ty":T}],"binds":[Binding],"steps":[S],"additional"?:T,"usesHistory":Boolean,"uses":[String]}`. `additional` is the type of the value that `also` passes to the additional updates.

### Actions

An action is `{"name":String,"summary":String,"attacker":Boolean,"binds":[Binding],"steps":[S],"usesHistory":Boolean,"uses":[String],"response"?:Response}`.

An action with `attacker` set to `true` is a step that an attacker can take. It behaves like any other action.

The only response is `{"kind":"withoutResponse","reason":String}`, which states that the action sends no response and why.

### Invariants

An invariant is `{"name":String,"basis":String,"formula":E,"when"?:{"setting":String,"option":String},"failsUnder":[{"option":String,"counterexample":String}]}`.

The formula is a Boolean expression over the state and the history. It holds initially, and every action preserves it, including the attacker actions. With `when`, this applies only to deployments that choose that option. `failsUnder` then names a counterexample for every other option of the setting. Without `when`, `failsUnder` is empty.

The formula cannot read a setting directly, but it can call a function that depends on a setting. Such a call uses the option that the deployment chose. An invariant has no `uses` key.

### Claims

A claim is `{"title":String,"proof":String,"variables":[{"name":String,"ty":T}],"premise":P,"conclusion":P}`. It states that the premise implies the conclusion for all values of the variables. A claim that reads the state holds for every state. A claim holds under every option of every setting. `proof` is `pending` or `external`.

### Counterexamples

A counterexample is a run that ends with a violated invariant. Its shape is `{"name":String,"settings":[{"setting":String,"option":String}],"start":[{"variable":String,"value":E}],"steps":[{"action":String,"args":[{"name":String,"value":E}]}]}`.

- `settings` chooses an option for every setting that the actions in `steps` use.
- When an invariant names the counterexample in `failsUnder`, `settings` also chooses the option of that entry for the `when` setting of the invariant, and an option for every setting that the formula of the invariant uses. A formula uses a setting through the functions that it calls.
- `start` replaces some variables of the initial state. The other variables keep their initial values, and the history is empty. The model does not claim that this state is reachable.
- The start state satisfies every invariant that applies under the chosen options. This rule covers only an invariant for which `settings` chooses the `when` setting and every setting that the formula uses.
- `args` gives a value for each `pick` of the action, by name. Every step happens.
- After the last step, the invariant that refers to this counterexample is false.

## Reference rules

A valid document satisfies all of the following rules. The Lean reference check reports each violation with its path.

- Names are unique within each top-level array. Types, events, and settings share one namespace.
- Every referenced type, constant, parameter, set of choices, setting, state variable, event, function, external, transition, action, invariant, requirement, document, actor, design decision, basis, and counterexample exists.
- Every referenced case, option, and field belongs to the named type or setting.
- Every `local` is bound where it is used. Each local name is bound only once within one declaration, including in separate branches.
- Every `match` covers each case exactly once.
- Calls and `run` statements have the right number of arguments.
- `uses` lists every setting that a declaration needs, and `usesHistory` is exact.
- An application does not depend on a setting, neither directly nor through a function that it calls.
- A counterexample chooses an option for every setting that the actions in its steps use.
- A counterexample that an invariant names in `failsUnder` chooses the option of that entry for the `when` setting of the invariant, and chooses every setting that the formula of the invariant uses.
- Each construct appears only where this page allows it.
- A text type has a minimum length that does not exceed its maximum length.
- The `under` chain of a requirement stays in one document and has no cycle.
- The `date` of a document is a day that exists, in the form `YYYY-MM-DD`.
- The `missing` expression of an identifier type or a text type is the `text` literal of that type with an empty value.
- A `text` literal of a text type satisfies the `charset` and the `length` of the type, unless its value is empty.

The reference check does not check the types of expressions. It also does not check the following producer obligations.

- A state variable is assigned at most once on each path.
- `apply` and `run` are the last statements on their paths.
- Functions, transitions, and constants have no cycles.
- `requires` conditions hold at every internal call.
- A `mapLit` has distinct keys.
- No `mapGet` expression reads a map whose values are events, `result` values, `outcome` values, or values of a setting type.
- A `text` literal of a type with `uri` set to `true` follows the URI syntax, unless its value is empty.
