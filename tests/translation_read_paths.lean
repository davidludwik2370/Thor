import ThorFlow
open ThorIdentity ThorFlow ThorSemantics

-- Querying a layout before the length and element type are known must fail.
def scalar := TypeTerm.atom "int" 8 8
def sized := TypeTerm.sized "N" (.variable "T")
example : canonical (fun k => if k == "N" then some (.ordinal 3) else some scalar) sized =
    .fixed 3 scalar := by decide
example : canonical (fun _ => some (.ordinal (-1))) sized ≠ .fixed 0 scalar := by decide
example : canonical (fun _ => some scalar) sized ≠ .fixed 8 scalar := by decide
example : measure 8 sized ⟨0,1⟩ = none := by decide

-- Both the direct rule and the lowered check exclude the upper endpoint.
example (d : Bool) : elementIndex 3 (-3) d = some 0 := by cases d <;> decide
example (d : Bool) : elementIndex 3 (-4) d = none := by cases d <;> decide
example (d : Bool) : elementIndex 3 3 d = none := by cases d <;> decide
example (d : Bool) : elementIndex 0 0 d = none := by cases d <;> decide

-- On the skipped branch no read executes. On the taken branch the first
-- trap stops the path before any effect of evaluating the second index.
def past : ReadStep := ⟨[],0,.literal 3,some 3,[]⟩
def nextCall : ReadStep := ⟨[],0,.call "next",some 2,[]⟩
def access : Guard := .flag (.path ⟨0,"xs",true,[past,nextCall],[],true,false⟩)
example (e : Context) (d : Bool) : access.run e d = stop .trap := by cases d <;> rfl
example (e : Context) (d : Bool) :
    (Guard.both (.atom []) access).run {e with test := fun _ => done false} d =
      done false := by rfl
example (e : Context) (d : Bool) :
    (Guard.either (.atom []) access).run {e with test := fun _ => done true} d =
      done true := by rfl

-- When a bound has an effect before trapping, its trace appears only once.
example (e : Context) (d : Bool) (s : World) :
    (readSteps {e with int := fun _ => ThorSemantics.bind (mark 42) (fun _ => stop .trap)}
      d false [] "xs" [nextCall,nextCall] s).2 = (mark 42 s).2 := by rfl
