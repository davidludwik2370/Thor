import CleanupCaseChecks

namespace Practical.Cleanup.TransferChecks
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Order Program Cases

def tmp := Place.temp 0
def row := Place.row 3 1
def grow := Code.action (Action.relocate first 16)
def watch := Code.register (Action.scoped first)
def view := Code.action (Action.borrow dest first 0 8)
def moveTo := Code.action (Action.install row first)

-- anon
#guard verify (seq [one tmp,touch tmp]) &&
  verify (seq [one tmp,later tmp,touch tmp]) &&
  verify (seq [one tmp,publish [tmp]]) &&
  verify (seq [one tmp,.action (.bind [none] [tmp])]) &&
  !verify (seq [one tmp,bind first tmp]) &&
  !verify (seq [one first,bind tmp first]) &&
  !verify (seq [one tmp,bind first tmp,.action (.erase first)]) &&
  verify (seq [one tmp,bind first tmp,free tmp])

-- revoked
#guard verify (seq [one first,view,touch dest,free first]) &&
  !verify (seq [one first,view,free dest]) &&
  !verify (seq [one first,view,publish [dest]]) &&
  !verify (seq [one first,view,grow,touch dest,free first]) &&
  !verify (seq [one first,bind dest first,free first,one first,touch dest,free first]) &&
  !verify (seq [one first,bind dest first,free first,free dest])

-- scoped
#guard verify (seq [one first,watch,grow,grow,touch first]) &&
  verify (seq [one first,watch,free first,one first]) &&
  !verify (seq [one first,watch,free first,.action (.alloc first 3 8)]) &&
  !verify (seq [one first,watch,one first]) &&
  !verify (seq [watch,one first]) &&
  !verify (seq [one first,watch,publish [first]])

-- taken
#guard verify (seq [one first,moveTo,publish [row]]) &&
  verify (seq [one first,moveTo,free row]) &&
  !verify (seq [one first,bind dest first,moveTo,touch dest,publish [row]]) &&
  !verify (seq [one first,bind dest first,moveTo,free dest,free row]) &&
  !verify (seq [one first,moveTo,one row,free row]) &&
  !verify (seq [one first,one row,moveTo,free row])

def guarded (mark polarity : Bool) (yes no : Cmd) :=
  seq [one first,.action (.mark 1 mark),.flag 1 polarity yes no,
       .flag 1 true (free row) (free first)]

-- conditional
#guard verify (guarded true true moveTo .skip) &&
  verify (guarded false true moveTo .skip) &&
  !verify (guarded true false moveTo .skip) &&
  !verify (guarded false false moveTo .skip)

-- assignment
#guard verify (seq [one first,one second,.action (.bind [some second,some first] [first,second]),
                    free first,publish [second]]) &&
  verify (seq [one first,one second,.action (.bind [none,some row] [first,second]),
                    free first,publish [row]]) &&
  !verify (seq [one first,one second,.action (.bind [some row,some row] [first,second]),
                    publish [row]]) &&
  !verify (seq [one first,.action (.bind [] [first]),free first]) &&
  verify (seq [one first,one second,bind row first,bind row second,free first,publish [row]])

end Practical.Cleanup.TransferChecks
