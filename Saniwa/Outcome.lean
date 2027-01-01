namespace Saniwa.Model

inductive Outcome (Error Done Recorded : Type) where
  | ok (event : Done)
  | failed (error : Error)
  | recorded (error : Error) (event : Recorded)
  deriving DecidableEq

end Saniwa.Model
