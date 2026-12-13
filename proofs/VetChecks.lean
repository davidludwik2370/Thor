-- Closed, executable controls for the ownership proof. These do not use
-- native_decide. Every answer, including each rejection, reduces in the kernel.
import VetReplay
import VetTickets

namespace VetChecks
open VetFlow

def alloc (x : Nat) := act (.make x 2)
def readAt (x : Nat) := act (.touch x 0)
def release (x : Nat) := act (.free x)
def withOwner (body : Code) := seq (alloc 0) (unwind 0 body)
def stale := seq (act (.copy 1 0)) (seq (release 0) (seq (alloc 0) (readAt 1)))

example : accepts (withOwner (loop (fork next (fork stop leave)))) := by decide +kernel
example : accepts (withOwner (loop (fork next (fork stop stale)))) = false := by decide +kernel
example : accepts (loop (seq (alloc 0) (unwind 0 stop))) := by decide +kernel
example : accepts (loop (seq (alloc 0) stop)) = false := by decide +kernel
example : accepts (loop (seq (alloc 0) next)) = false := by decide +kernel
example : accepts (withOwner (seq leave (release 0))) := by decide +kernel
example : accepts (seq (alloc 0) (seq leave (unwind 0 done))) = false := by decide +kernel
example : accepts (withOwner (seq (act (.copy 1 0)) (unwind 1 leave))) = false := by decide +kernel
example : accepts (withOwner (seq (alloc 1) (seq (release 0) (act (.copy 0 1))))) := by decide +kernel

def borrow := call (some false) 1 0 (result 0)
def fresh := call (some true) 1 0 (seq (alloc 1) (result 1))
example : accepts (withOwner (dispatch [borrow,borrow])) := by decide +kernel
example : accepts (withOwner (dispatch [])) = false := by decide +kernel
example : accepts (withOwner (dispatch [borrow,fresh])) = false := by decide +kernel
example : accepts (withOwner (seq fresh (release 1))) := by decide +kernel
example : accepts (withOwner (seq borrow (release 1))) = false := by decide +kernel
example : accepts (withOwner (call (some true) 1 0 (result 0))) = false := by decide +kernel
example : accepts (withOwner (call (some false) 1 0
  (seq (alloc 2) (result 0)))) = false := by decide +kernel
example : accepts (withOwner (call (some true) 1 0
  (seq (alloc 2) (unwind 2 (result 2))))) = false := by decide +kernel

open VetOwnership

example : refinesCheck (.pair (.loan [0]) (.owner 1)) (.pair (.loan [0,2]) (.owner 1)) :=
  by decide +kernel
example : refinesCheck (.pair (.loan [1]) (.owner 1)) (.pair (.loan [0,2]) (.owner 1)) = false :=
  by decide +kernel
example : refinesCheck (.loan []) (.loan [0]) = false := by decide +kernel
example : refinesCheck (.owner 1) (.owner 2) = false := by decide +kernel
example : ¬(specialize (fun _ => 7) (.pair (.owner 0) (.owner 1))).owners.Nodup := by
  decide +kernel

open VetTickets

def strong : Ticket := ⟨1,.strong⟩
def weak : Ticket := ⟨2,.weak⟩
def reader : Ticket := ⟨3,.read⟩
def holding := play initial [.acquire strong .weak, .acquire strong .read, .release strong]
def closing : List Event :=
  [.acquire weak .strong, .release strong, .release reader, .release reader, .release weak]
example : pinned holding.cell := by decide +kernel
example : allowed holding weak .strong = false := by decide +kernel
example : (play holding closing).active = [] := by decide +kernel
example : destructions holding closing = 1 := by decide +kernel
example : step initial (.release ⟨1,.read⟩) = initial := by decide +kernel
example : step initial (.acquire ⟨0,.strong⟩ .strong) = initial := by decide +kernel
example : allowed (step initial (.acquire strong .write)) strong .read = false := by decide +kernel
example : allowed (step initial (.acquire strong .read)) strong .write = false := by decide +kernel

end VetChecks
