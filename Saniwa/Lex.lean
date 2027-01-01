import Lean
open Lean Parser PrettyPrinter

namespace Saniwa

private def idChar (c : Char) : Bool := c.isAlphanum || c == '/' || c == '-'

def ruleIdFn : ParserFn := fun c s =>
  let start := s.pos
  let s := takeWhileFn idChar c s
  if s.hasError then s
  -- Backtrack so that a list of IDs does not consume the first word of the next line.
  else if !(c.extract start s.pos).contains '/' || !(c.get start).isAlpha then
    (s.setPos start).mkError "an ID (a word that starts with a letter and contains /)"
  else mkNodeToken `Saniwa.ruleId start true c s

def ruleId : Parser := { fn := ruleIdFn }

@[combinator_formatter ruleId] def ruleId.formatter : Formatter :=
  Formatter.visitAtom `Saniwa.ruleId
@[combinator_parenthesizer ruleId] def ruleId.parenthesizer : Parenthesizer :=
  Parenthesizer.visitToken

def docIdFn : ParserFn := fun c s =>
  let start := s.pos
  let s := takeWhileFn idChar c s
  if s.hasError then s
  else if s.pos == start || (c.extract start s.pos).contains '/' || !(c.get start).isAlpha then
    (s.setPos start).mkError "a document ID (a word that starts with a letter and has no /)"
  else mkNodeToken `Saniwa.docId start true c s

def docId : Parser := { fn := docIdFn }

@[combinator_formatter docId] def docId.formatter : Formatter :=
  Formatter.visitAtom `Saniwa.docId
@[combinator_parenthesizer docId] def docId.parenthesizer : Parenthesizer :=
  Parenthesizer.visitToken

-- Trailing parsers do not index identifiers as keywords, so register under `ident` too.
def wordAnd : Parser := nonReservedSymbol "and" true
def wordIs : Parser := nonReservedSymbol "is" true
def wordImplies : Parser := nonReservedSymbol "implies" true
def wordNot : Parser := nonReservedSymbol "not" true
def wordOr : Parser := nonReservedSymbol "or" true

@[combinator_formatter wordAnd] def wordAnd.formatter : Formatter :=
  Formatter.nonReservedSymbolNoAntiquot.formatter "and"
@[combinator_parenthesizer wordAnd] def wordAnd.parenthesizer : Parenthesizer :=
  Parenthesizer.visitToken
@[combinator_formatter wordIs] def wordIs.formatter : Formatter :=
  Formatter.nonReservedSymbolNoAntiquot.formatter "is"
@[combinator_parenthesizer wordIs] def wordIs.parenthesizer : Parenthesizer :=
  Parenthesizer.visitToken
@[combinator_formatter wordImplies] def wordImplies.formatter : Formatter :=
  Formatter.nonReservedSymbolNoAntiquot.formatter "implies"
@[combinator_parenthesizer wordImplies] def wordImplies.parenthesizer : Parenthesizer :=
  Parenthesizer.visitToken
@[combinator_formatter wordNot] def wordNot.formatter : Formatter :=
  Formatter.nonReservedSymbolNoAntiquot.formatter "not"
@[combinator_parenthesizer wordNot] def wordNot.parenthesizer : Parenthesizer :=
  Parenthesizer.visitToken
@[combinator_formatter wordOr] def wordOr.formatter : Formatter :=
  Formatter.nonReservedSymbolNoAntiquot.formatter "or"
@[combinator_parenthesizer wordOr] def wordOr.parenthesizer : Parenthesizer :=
  Parenthesizer.visitToken

end Saniwa
