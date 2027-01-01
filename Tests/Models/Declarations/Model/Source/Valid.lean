/-
A file with everything that can surround declarations.
-/
import Saniwa.Load

/-! ## A section of the module -/

-- A line comment before the first declaration.

rule first (flag : Bool) : Bool -- a comment after a header
  "Returns the flag"
  flag /- a comment after a body -/

/-- The number of desks. -/
def desks : Nat := 1

theorem oneDesk : desks = 1 := rfl

#check desks

section

set_option autoImplicit true

local notation "⟪" x "⟫" => Nat.succ x

def wrapped : Nat := ⟪desks⟫

end

namespace Reading

scoped syntax "shelf_number" : term

scoped macro_rules
  | `(shelf_number) => `(2)

def shelf : Nat := shelf_number

end Reading

open Reading in
def opened : Nat := shelf_number

open Reading

set_option maxRecDepth 512 in
def again : Nat := shelf_number

syntax "open_the_desk" : command

macro_rules
  | `(open_the_desk) => `(def isOpened : Bool := true)

open_the_desk

mutual
  def even : Nat → Bool
    | 0 => true
    | n + 1 => odd n
  def odd : Nat → Bool
    | 0 => false
    | n + 1 => even n
end

/-- info: desks : Nat -/
#guard_msgs in
#check desks

#guard_msgs in
/-- The number of chairs. -/
def chairs : Nat := 2

#guard_msgs (drop info) in
rule second (flag : Bool) : Bool
  "Returns the flag"
  flag

/-- info: desks : Nat -/
#guard_msgs in
#check desks



#saniwa_model "OUTPUT"

rul this line is below the command
