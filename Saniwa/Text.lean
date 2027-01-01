namespace Saniwa.Text

inductive Charset where
  | ascii | base64url | unreserved | text | multilineText
  deriving Inhabited, BEq, DecidableEq

def Charset.all : List Charset := [.ascii, .base64url, .unreserved, .text, .multilineText]

def Charset.name : Charset → String
  | .ascii => "ascii"
  | .base64url => "base64url"
  | .unreserved => "unreserved"
  | .text => "text"
  | .multilineText => "multilineText"

private def isControl (c : Char) : Bool := c.val ≤ 0x1F || (0x7F ≤ c.val && c.val ≤ 0x9F)

def Charset.allows : Charset → Char → Bool
  | .ascii, c => 0x20 ≤ c.val && c.val ≤ 0x7E
  | .base64url, c => c.isAlphanum || c == '-' || c == '_'
  | .unreserved, c => c.isAlphanum || c == '-' || c == '.' || c == '_' || c == '~'
  | .text, c => !isControl c
  | .multilineText, c => !isControl c || c == '\t' || c == '\n' || c == '\r'

def inCharset (charset : Option Charset) (value : String) : Bool :=
  charset.all fun c => value.toList.all c.allows

def inLength (length : Option (Nat × Nat)) (value : String) : Bool :=
  length.all fun (min, max) => min ≤ value.length && value.length ≤ max

def wellFormed (charset : Option Charset) (length : Option (Nat × Nat)) (value : String) : Bool :=
  inCharset charset value && inLength length value

opaque isUri : String → Bool

end Saniwa.Text
