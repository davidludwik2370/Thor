import ThorLocalNative

open ThorLocalNative ThorLocalTyping ThorLocalAccess
open ThorLocalEmission (tokensAt)
open ThorInput (Bytes)
open ThorFrontInfer (Ty)

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
namespace LocalNativeTests

def unit : UnitId := ⟨0,0⟩
def lib : UnitId := ⟨1,0⟩
def int := atom "int"
def slice := Ty.wrap "[]" int
def dyn := Ty.wrap "[dynamic]" int
def alloc := atom "Allocator"
example : selfStored (.nominal "A" (.nominal "B" dyn)) = true := by decide +kernel
example : selfStored (.nominal "A" (.mapOf int slice)) = true := by decide +kernel
example : selfStored (.nominal "A" slice) = false := by decide +kernel
example : selfStored (.wrap "[]" dyn) = false := by decide +kernel
def scope (extra : Bindings) : Scope :=
  ⟨unit, extra ++ ["int","i16","bool","f64","u8","string"].zipIdx.map
    (fun (n,i) => (n,(lib,i),.typeOf (atom n))),[]⟩

-- Only fixture procedure signatures and outer locals enter the environment.
-- A function call here produces fresh results. A place is read from the store.
def store (extra : Bindings) : Store := extra.filterMap fun
  | (_,site,.values [t]) => some (site,⟨t,.fresh⟩)
  | _ => none

def summaries (raw : Bytes) (s : Scope) : Summaries := fun e => do
  let fact ← infer (rules raw) s e
  let ts ← results false fact.meaning
  return ts.map (fun _ => .fresh)

def check (raw : Bytes) (pos : Nat) (c : Context) (extra : Bindings)
    (fs : Factories) (suffix : String) (actual : Evidence) :=
  let skip := (((tokensAt raw 0).getD []).takeWhile (·.pos < pos)).length
  let s := scope extra
  replay (rules raw) accepts (fun _ _ => none) s (store extra) (summaries raw s)
    raw skip c fs (bytes suffix) actual

-- A physical file can disagree with its origin-mapped token stream even
-- when the number of tokens is unchanged.
def roundTrip (src dst : String) := do
  let out ← ThorLocalEmission.compile (bytes src) 0 0 false
  let _ ← reread {out with file := bytes dst} 0
  return true

example : roundTrip "x :> 1;" "x := 1;" = some true := by decide +kernel
example : roundTrip "x :> 1;" "x :> 1;" = none := by decide +kernel
example : roundTrip "x :> 1;" "x := 2;" = none := by decide +kernel
example : roundTrip "x :> 1;" "x := 1 + 0;" = none := by decide +kernel
example : roundTrip "x :> 1;" "x := 1" = some true := by decide +kernel
example : roundTrip "x ~:= f();" "x := f();" = some true := by decide +kernel
example : roundTrip "x ~:= f();" "x := g();" = none := by decide +kernel
example : roundTrip "x ~:= f();" "x ~:= f();" = none := by decide +kernel

-- The parser must reject a malformed binding before observing any native data.
def valid (str : String) :=
  let raw := bytes str
  let s := scope []
  (lower (rules raw) accepts (fun _ _ => none) s [] (summaries raw s) raw 0 ⟨7,some 3,"t"⟩).isSome
example : valid "x, x := 3, 4;" = false := by decide +kernel
example : valid "x, y := 1;" = false := by decide +kernel
example : valid "x: bool > 2;" = false := by decide +kernel
example : valid "x :> x;" = false := by decide +kernel
example : valid "x: int;" = true := by decide +kernel
example : valid "x, y :> 1, 2;" = true := by decide +kernel

end LocalNativeTests
open LocalNativeTests
