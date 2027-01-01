import Saniwa.Syntax
import Tests.OptionalEvent

event ParcelSeen { book : BookId } from seeParcel

event ParcelWeighed { book : BookId } from weighParcel

event ParcelSent { book : BookId } from sendParcel

event ParcelHeld { book : BookId } from sendParcel

event ParcelStamped { book : BookId } from stampParcel

rule seeParcel (value : BookId) (returned : Bool) (failure : Bool) : Option ParcelSeen
  "Sees a parcel"
  if returned and failure then Some(ParcelSeen { book : value }) else None

rule weighParcel (value : BookId) (returned : Bool) (failure : Bool)
    : ParcelWeighed or LendError
  "Weighs a parcel"
  require returned and failure
    else Reserved [parcel/rule]
  ok ParcelWeighed { book : value }

rule sendParcel (value : BookId) (returned : Bool) (failure : Bool)
    : ParcelSent or LendError records ParcelHeld
  "Sends a parcel"
  require returned
    else NotAvailable [parcel/rule]
  require failure
    else Reserved [parcel/rule] record ParcelHeld { book : value }
  ok ParcelSent { book : value }

rule stampParcel (value : BookId) (returned : BookId) (failure : BookId) : ParcelStamped
  "Stamps a parcel"
  ParcelStamped { book : if value = returned then failure else value }

basis parcel/rule
  "A parcel is sent when both marks are set"
  applies library/loan/shelf

open Saniwa.Model Subject

private def parcel : BookId := ⟨"b1"⟩

#guard ((seeParcel parcel true true).map (·.book)) == some parcel
#guard (seeParcel parcel true false).isNone
#guard ((weighParcel parcel true true).toOption.map (·.book)) == some parcel
#guard weighParcel parcel false true matches .error .Reserved
#guard sendParcel parcel true true matches .ok _
#guard sendParcel parcel false true matches .failed .NotAvailable
#guard sendParcel parcel true false matches .recorded .Reserved _
#guard (stampParcel parcel ⟨"b2"⟩ ⟨"b3"⟩).book == parcel

example (value : BookId) (returned failure : Bool) (seen : ParcelSeen)
    (made : seeParcel value returned failure = some seen) :
    seeParcel.raw value returned failure = some seen.data :=
  seeParcel.gives value returned failure seen made

example (value : BookId) (returned failure : Bool) (weighed : ParcelWeighed)
    (made : weighParcel value returned failure = .ok weighed) :
    weighParcel.raw value returned failure = .ok weighed.data :=
  weighParcel.gives value returned failure weighed made

example (value : BookId) (returned failure : Bool) (sent : ParcelSent)
    (made : sendParcel value returned failure = .ok sent) :
    sendParcel.raw value returned failure = .ok sent.data :=
  sendParcel.gives value returned failure sent made
