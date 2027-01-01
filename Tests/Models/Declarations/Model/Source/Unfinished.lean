import Saniwa.Load

state
  isOpen : Bool = false

transition open_ (flag : Bool)
  require

#saniwa_model "OUTPUT"
