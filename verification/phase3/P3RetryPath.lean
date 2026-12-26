import P3Mode

/- An ordinary invocation can introduce each of the two backend
   switches at most once, in either order. A rewrite of generated
   source leaves this command state intact. -/
namespace Production.Delivery
open PartC
open ThorShipCall (Call retry)
set_option autoImplicit false

theorem noSerial (c : Call) : serialAllowed (serialCall c) = false := by
  simp [serialAllowed,serialCall,List.any_append,
    show "-thread-count:1".startsWith "-thread-count:" = true by decide +kernel]

theorem noSerialAfterModule (c : Call) :
    serialAllowed (retry (serialCall c)) = false := by
  simp [serialAllowed,serialCall,retry,List.filter_append,List.any_append,
    show "-thread-count:1".startsWith "-thread-count:" = true by decide +kernel]

theorem noModules (c : Call) : (retry c).2.1.contains "-use-single-module" = true := by
  simp [retry]

theorem noModulesAfterSerial (c : Call) :
    (serialCall (retry c)).2.1.contains "-use-single-module" = true := by
  simp [serialCall,retry]

variable {c last : Call}

theorem unchanged (path : Adjusted c last)
    (m : c.2.1.contains "-use-single-module" = true) (s : serialAllowed c = false) :
    last = c := by
  cases path with
  | same => rfl
  | modules fresh _ => rw [fresh] at m; contradiction
  | serial fresh _ => rw [fresh] at s; contradiction

theorem forms (path : Adjusted c last) :
    last = c ∨
    (c.2.1.contains "-use-single-module" = false ∧
      (last = retry c ∨ (serialAllowed (retry c) ∧ last = serialCall (retry c)))) ∨
    (serialAllowed c ∧
      (last = serialCall c ∨ ((serialCall c).2.1.contains "-use-single-module" = false ∧
        last = retry (serialCall c)))) := by
  cases path with
  | same => exact .inl rfl
  | modules fresh rest =>
    refine .inr (.inl ⟨fresh,?_⟩)
    cases rest with
    | same => exact .inl rfl
    | modules bad _ => rw [noModules] at bad; contradiction
    | serial ok tail =>
      exact .inr ⟨ok,unchanged tail (noModulesAfterSerial c) (noSerial _)⟩
  | serial fresh rest =>
    refine .inr (.inr ⟨fresh,?_⟩)
    cases rest with
    | same => exact .inl rfl
    | serial bad _ => rw [noSerial] at bad; contradiction
    | modules ok tail =>
      exact .inr ⟨ok,unchanged tail (noModules _) (noSerialAfterModule c)⟩

theorem environment (path : Adjusted c last) : last.1 = c.1 ∧ last.2.2 = c.2.2 := by
  induction path with
  | same => exact ⟨rfl,rfl⟩
  | modules _ _ ih | serial _ _ ih => exact ih

theorem rawSerial (j : Job) (ds) (raw : j.raw = true) :
    react j ds .serial = .halt (.refused ds) := by simp [react,raw]

theorem serialOnce (j : Job) (ds) :
    react (j.again (serialCall j.command) j.bundle) ds .serial = .halt (.refused ds) := by
  simp [react,Job.again,noSerial]

end Production.Delivery
