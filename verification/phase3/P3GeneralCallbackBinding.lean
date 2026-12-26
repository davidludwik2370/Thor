import P3GeneralConditions

namespace Production.Standard.General.Application.Callable
open PartC
set_option autoImplicit false

-- The denotation of a stored callback is typed even when it is nil.
-- A direct selection supplies both the source type and the instance.
def Formed (facts : ParameterUse.Facts) (table : Callee → Option Header) (x : Cell) :=
  ∀ k, x.target = some k → accepts facts table x.declared k

-- Assignment, by-value argument passing and return use this same rule
-- after the surrounding construct supplies the destination declaration.
-- No later lookup through the source cell participates in invocation.
def Copies (src dst : Cell) :=
  ParameterUse.Forwards dst.declared.signature src.declared.signature ∧ dst.target = src.target

variable {facts : ParameterUse.Facts} {table : Callee → Option Header} {a b c : Cell}

theorem initial {ps} (ok : Conditions.select table ps = some a) : Formed facts table a := by
  obtain ⟨p,_,_,entry,rfl,_⟩ := Conditions.justified ok
  intro k same
  cases same
  exact ⟨_,entry,rfl,ParameterUse.direct _ _⟩

theorem preserves (ok : Formed facts table a) (copy : Copies a b) : Formed facts table b := by
  intro k atKey
  obtain ⟨h,found,key,fits⟩ := ok k (copy.2.symm.trans atKey)
  exact ⟨h,found,key,ParameterUse.pass fits copy.1⟩

theorem composeCopies (first : Copies a b) (second : Copies b c) : Copies a c :=
  ⟨ParameterUse.transitive first.1 second.1,second.2.trans first.2⟩

-- A typed copy justifies the corresponding storage update. The reverse
-- is insufficient: a target compatible with both types cannot restore
-- a purity guarantee lost through an ordinary procedure variable.
theorem storeCopy (ok : Formed facts table a) (copy : Copies a b) (dest : Cell)
    (same : dest.declared = b.declared) : Set facts table dest a.target b := by
  obtain ⟨decl,k⟩ := b
  change dest.declared = decl at same
  subst decl
  have exactKey : k = a.target := copy.2
  subst k
  have valid := preserves ok copy
  cases key : a.target with
  | none => exact .clear
  | some k => exact .put (valid k key)

theorem retained {xs} (ok : Formed facts table a) (updates : Writes facts table a xs b) :
    Formed facts table b := by
  cases updates with
  | start => exact ok
  | more _ change => exact fun k hit => (latest change).2 k ((latest change).1.symm.trans hit)

theorem noStrengthening (source : a.declared.pureFn = false)
    (dest : b.declared.pureFn = true) : ¬ Copies a b := by
  intro copy
  exact Bool.false_ne_true (source.symm.trans (copy.1.1.1 dest))

-- Regression for both a selected specialization and a typed nil.
-- Only the declared purity is changed. The key is identical throughout.
theorem erased (h : Header) (k : Option Callee) :
    let f : Cell := ⟨{h with pureFn := true},k⟩
    let p : Cell := ⟨{h with pureFn := false},k⟩
    Copies f p ∧ ¬ Copies p f :=
  ⟨⟨⟨⟨by simp [ParameterUse.bare,Linking.Head.signature],rfl,rfl,rfl⟩,fun _ h => h⟩,rfl⟩,noStrengthening rfl rfl⟩

end Production.Standard.General.Application.Callable

