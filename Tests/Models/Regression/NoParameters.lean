import Saniwa.Syntax

event Opened { open : Bool } from opening

event Dimmed { open : Bool } from dimming

event Closed { open : Bool } from closing

event Refused { open : Bool } from closing

rule opening : Opened
  "Opens the desk"
  Opened { open : true }

rule dimming : Option Dimmed
  "Dims the desk"
  Some(Dimmed { open : true })

rule closing : Closed or LendError records Refused
  "Closes the desk"
  require true
    else Reserved [none/desk] record Refused { open : false }
  ok Closed { open : false }

basis none/desk
  "The desk is always ready"
  applies library/loan/shelf
