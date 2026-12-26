import ThorSafety

open ThorFlow ThorSafety
set_option maxRecDepth 8192

namespace BufferChecks
def init : Body := .memory (.fresh "a" 4 false)
def release : Body := .memory (.drop "a")
def leave : Body := .atom ["return"]
def guarded : Body := .branch (.atom ["true"]) (.block leave) .empty false
def early : Body := .seq init (.scoped release (.seq guarded release))
def fixed : Body := .seq init (.seq (.memory (.windowed "a" "b" 1 3))
  (.seq (.memory (.windowed "b" "c" 1 2)) (.seq (.memory (.write "c" 0 7)) release)))

example : certificate early := by decide +kernel
example : certificate fixed := by decide +kernel
example : ¬ certificate (.seq init (.seq guarded release)) := by decide +kernel
example : ¬ certificate (.seq init (.scoped release release)) := by decide +kernel
example : ¬ certificate (.seq init (.scoped leave release)) := by decide +kernel
example : ¬ certificate (.seq init (.branch (.atom ["maybe"]) release release true)) := by decide +kernel
example : certificate (.seq init (.branch (.atom ["false"]) leave release true)) := by decide +kernel
example : ¬ certificate (.seq init (.seq init release)) := by decide +kernel
example : ¬ certificate (.owner 1 "b" (.fresh "a" 4 false) release) := by decide +kernel
example : ¬ certificate (.owner 1 "a" (.fresh "a" 4095 false) .empty) := by decide +kernel
example : ¬ certificate (.seq init (.seq (.memory (.windowed "a" "b" 2 5)) release)) := by decide +kernel
example : ¬ certificate (.seq init (.seq (.memory (.windowed "a" "b" 3 2)) release)) := by decide +kernel
example : ¬ certificate (.seq init (.seq (.memory (.windowed "a" "b" 1 2))
    (.seq (.memory (.read "b" 1)) release))) := by decide +kernel
example : ¬ certificate (.seq init (.seq (.memory (.borrow "a" "b"))
    (.seq (.memory (.drop "b")) release))) := by decide +kernel

def appendA : Body := .memory (.append "a" 3)
def realloc : Body := .owner 1 "a" (.fresh "a" 0 true) (.seq appendA
  (.seq (.memory (.borrow "a" "b")) (.seq appendA (.memory (.read "b" 0)))))
example : ¬ certificate realloc := by decide +kernel
example : (projectBody (binders realloc).idxOf realloc).isNone := by decide +kernel
example : certificate (.owner 1 "a" (.fresh "a" 0 true) (.seq appendA
    (.seq (.memory (.give "a" "b")) (.memory (.drop "b"))))) := by decide +kernel

def fmt : Body := .memory (.temporary 1 2 3 4 "n" "item " "")
example : certificate (.seq (.atom ["n",":=","4"]) fmt) := by decide +kernel
example : ¬ certificate fmt := by decide +kernel
example : ¬ certificate (.atom ["n",":=","2147483648"]) := by decide +kernel
example : decimal "1234567890" = some 1234567890 := by decide +kernel
example : decimal "" = none := by decide +kernel
example : decimal "00000000000" = none := by decide +kernel
example : decimal "4x" = none := by decide +kernel

def copying : ThorLink.Procedure :=
  ⟨"dup",["fn","(","x",":","[","]","int",")","->","[","]","int"],
   .cloneResult "x" 3,[],some 3,false,false⟩
example : (effectOf copying).isSome := by decide +kernel
example : (effectOf {copying with code := .cloneResult "y" 3}).isNone := by decide +kernel
example : (effectOf {copying with scratch := some 4}).isNone := by decide +kernel
example : (effectOf {copying with declaration := true}).isNone := by decide +kernel
example : (effectOf {copying with dependent := true}).isNone := by decide +kernel
example : (effectOf {copying with heading := ["proc"]}).isNone := by decide +kernel
example : ¬ pureCalls [] (.memory (.clone "x" "dup" "y")) := by decide +kernel

-- The copied range contains one item despite a four-item backing allocation.
def copied (i : Nat) : VetReplay.Program := .seq (.act (.make 0 4)) (.unwind 0
  (.seq (.act (.slice 1 0 2 (some 3))) (.seq (.cloneView 2 1)
    (.unwind 2 (.act (.touch 2 i))))))
example : VetReplay.checks (copied 0) := by decide +kernel
-- Bounds alone permit a checked trap. Entry certification also requires
-- normal completion, so an index past the subview still fails the joint check.
example : VetReplay.checks (copied 1) := by decide +kernel
example : ¬ certificate (.owner 0 "a" (.fresh "a" 4 false)
    (.seq (.memory (.windowed "a" "b" 2 3))
     (.owner 1 "c" (.clone "b" "dup" "c") (.memory (.read "c" 1))))) := by decide +kernel
def beforeUse : VetReplay.Program := .seq (.act (.make 0 4))
    (.seq (.act (.slice 1 0 2 (some 3))) (.cloneView 2 1))
example : (VetReplay.bounds beforeUse).test {} (fun s _ =>
    (s.get 2).map VetAccess.View.len == some 1) := by decide +kernel
end BufferChecks
