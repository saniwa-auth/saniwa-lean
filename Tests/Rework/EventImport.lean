import Tests.Rework.EventImportFirst
import Tests.Rework.EventImportSecond

open Saniwa.Model Subject

private def copy : BookId := ⟨"b1"⟩

#guard decide ((weedCopy copy).data = (weedCopy copy).data)
#guard decide ((bindCopy copy).data = (bindCopy copy).data)
#guard decide (weedCopy copy = weedCopy copy)
#guard decide (bindCopy copy = bindCopy copy)
