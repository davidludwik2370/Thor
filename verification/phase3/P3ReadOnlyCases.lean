import P3OwnerCases

namespace Production.Standard.Calls.Owners
open PartC
set_option autoImplicit false

-- A phase barrier never changes the origin of a reference. This
-- statement permits any number of barriers, including none.
def delay (xs : List Step) : List Site → List Step
  | [] => xs
  | p::ps => [.retained p (delay xs ps)]

theorem retainedOrigin (check : Check) (xs : List Step) (sites : List Site) :
    readOrigin check (delay xs sites) = readOrigin check xs := by
  induction sites with
  | nil => rfl
  | cons p ps ih => rw [delay,readOrigin,originStep,ih]

theorem wholeView (c : Check) (slot p q) (sites : List Site) :
    readOrigin c (delay [.read p slot,.view q] sites) = protectedAt c slot := by
  rw [retainedOrigin,readOrigin]

theorem produced (c : Check) (slot p q key) (sites : List Site) :
    readOrigin c (delay [.read p slot,.call q key 1] sites) = none := by
  rw [retainedOrigin]
  rfl

end Production.Standard.Calls.Owners

namespace Production.Standard.Packages.Owned
open Calibration (trial)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

-- A writable alias is rejected at its creation, with or without
-- a subsequent write. An immutable alias preserves the full path.
example : fault (replaceUse "alias := #runtime(b); alias[0] = 4") =
    some ("binding-slice",(267,272),[(248,249)]) := by decide +kernel
example : fault (replaceUse "alias := #runtime(b[:]); alias[0] = 4") =
    some ("binding-slice",(267,272),[(248,249)]) := by decide +kernel
example : fault (replaceUse "alias := #runtime(b); fmt.println(read(alias))") =
    some ("binding-slice",(267,272),[(248,249)]) := by decide +kernel
example : fault (replaceUse "alias := #runtime(b); second := #runtime(alias); second[0] = 4") =
    some ("binding-slice",(267,272),[(248,249)]) := by decide +kernel
example : fault (replaceUse "alias :> #runtime(b); alias[0] = 4") =
    some ("binding-slice",(289,297),[(248,249),(267,272)]) := by decide +kernel
example : fault (replaceUse "alias :> #runtime(b[:]); alias[0] = 4") =
    some ("binding-slice",(292,300),[(248,249),(267,272)]) := by decide +kernel
example : fault (replaceUse "alias :> #runtime(b); second :> #runtime(alias); second[0] = 4") =
    some ("binding-slice",(316,325),[(248,249),(267,272),(289,295)]) := by decide +kernel
example : trial (replaceUse "alias :> #runtime(b); fmt.println(read(alias))") 120 190 =
    some [Blocks.newline 8,Blocks.newline 8] := by decide +kernel
example : trial (replaceUse "alias := #runtime(a); alias[0] = 5; fmt.println(read(a))") 120 190 =
    some [Blocks.newline 5,Blocks.newline 8] := by decide +kernel

end Production.Standard.Packages.Owned
