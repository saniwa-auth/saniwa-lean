/-!
The `URI` rule of RFC 3986, section 3. Every definition uses structural recursion, so a proof can
evaluate it.
-/

namespace Saniwa.Text

namespace Uri

private def isHex (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def unreserved (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '.' || c == '_' || c == '~'

private def subDelim (c : Char) : Bool :=
  ['!', '$', '&', '\'', '(', ')', '*', '+', ',', ';', '='].contains c

private def pathChar (c : Char) : Bool :=
  unreserved c || subDelim c || c == ':' || c == '@' || c == '/'

private def queryChar (c : Char) : Bool := pathChar c || c == '?'

/-- Every character is allowed, or is part of a percent-encoded octet. -/
private def encoded (allowed : Char → Bool) : List Char → Bool
  | [] => true
  | '%' :: a :: b :: rest => isHex a && isHex b && encoded allowed rest
  | c :: rest => c != '%' && allowed c && encoded allowed rest

private def splitAt (separator : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: rest =>
    match splitAt separator rest with
    | first :: others =>
      if c == separator then [] :: first :: others else (c :: first) :: others
    | [] => [[c]]

private def decimalOctet : List Char → Bool
  | [a] => a.isDigit
  | [a, b] => '1' ≤ a && a ≤ '9' && b.isDigit
  | ['1', b, c] => b.isDigit && c.isDigit
  | ['2', b, c] => ('0' ≤ b && b ≤ '4' && c.isDigit) || (b == '5' && '0' ≤ c && c ≤ '5')
  | _ => false

private def ipv4 (chars : List Char) : Bool :=
  let octets := splitAt '.' chars
  octets.length == 4 && octets.all decimalOctet

private def h16 (chars : List Char) : Bool :=
  1 ≤ chars.length && chars.length ≤ 4 && chars.all isHex

/-- The number of 16-bit pieces. An IPv4 address counts as two, and can only be the last group. -/
private def pieces (allowIpv4 : Bool) : List (List Char) → Option Nat
  | [] => some 0
  | [last] => if h16 last then some 1 else if allowIpv4 && ipv4 last then some 2 else none
  | group :: rest => if h16 group then (pieces allowIpv4 rest).map (· + 1) else none

private def splitElision : List Char → Option (List Char × List Char)
  | ':' :: ':' :: rest => some ([], rest)
  | c :: rest => (splitElision rest).map fun (before, after) => (c :: before, after)
  | [] => none

private def side (allowIpv4 : Bool) (chars : List Char) : Option Nat :=
  if chars.isEmpty then some 0 else pieces allowIpv4 (splitAt ':' chars)

private def ipv6 (chars : List Char) : Bool :=
  match splitElision chars with
  | none => pieces true (splitAt ':' chars) == some 8
  | some (before, after) =>
    match side false before, side true after with
    | some left, some right => left + right ≤ 7
    | _, _ => false

private def ipLiteral : List Char → Bool
  | [] => false
  | c :: rest =>
    if c == 'v' || c == 'V' then
      let version := rest.takeWhile (· != '.')
      !version.isEmpty && version.all isHex &&
        match rest.dropWhile (· != '.') with
        | '.' :: address =>
          !address.isEmpty && address.all fun c => unreserved c || subDelim c || c == ':'
        | _ => false
    else ipv6 (c :: rest)

private def port : List Char → Bool
  | [] => true
  | ':' :: digits => digits.all Char.isDigit
  | _ => false

private def hostAndPort : List Char → Bool
  | '[' :: rest =>
    match rest.dropWhile (· != ']') with
    | ']' :: after => ipLiteral (rest.takeWhile (· != ']')) && port after
    | _ => false
  | chars =>
    encoded (fun c => unreserved c || subDelim c) (chars.takeWhile (· != ':')) &&
      port (chars.dropWhile (· != ':'))

private def authority (chars : List Char) : Bool :=
  match chars.dropWhile (· != '@') with
  | '@' :: rest =>
    encoded (fun c => unreserved c || subDelim c || c == ':') (chars.takeWhile (· != '@')) &&
      hostAndPort rest
  | _ => hostAndPort chars

private def hierarchicalPart : List Char → Bool
  | '/' :: '/' :: rest =>
    authority (rest.takeWhile (· != '/')) && encoded pathChar (rest.dropWhile (· != '/'))
  | path => encoded pathChar path

private def scheme : List Char → Bool
  | [] => false
  | c :: rest =>
    c.isAlpha && rest.all fun c => c.isAlphanum || c == '+' || c == '-' || c == '.'

private def afterScheme (chars : List Char) : Bool :=
  let beforeFragment := chars.takeWhile (· != '#')
  hierarchicalPart (beforeFragment.takeWhile (· != '?')) &&
    encoded queryChar ((beforeFragment.dropWhile (· != '?')).drop 1) &&
    encoded queryChar ((chars.dropWhile (· != '#')).drop 1)

end Uri

def isUri (value : String) : Bool :=
  let chars := value.toList
  match chars.dropWhile (· != ':') with
  | ':' :: rest => Uri.scheme (chars.takeWhile (· != ':')) && Uri.afterScheme rest
  | _ => false

end Saniwa.Text
