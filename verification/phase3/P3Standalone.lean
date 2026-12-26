import P3Root

namespace Production.Scaffold
open PartC
set_option autoImplicit false

-- No check, edit, warm-cache substitute, retry or reprint is allowed
-- between the actual generation result and the independent Odin reader.
def IsReturn (p : Parts) (a : Attempt) (x : Input) (y : Target) :=
  ∃ r session, Native.ObservedFiles p.machine a x y r ∧
    Load.readOptions p.driver a.platform x = some session ∧
    y.settings = r.entry.prefix ++ requested session ∧
    Origins.configuration p.spec.thor a.platform x = some (options session) ∧
    Surface.Covered (p.contract.reader a.platform y.settings) y.files r.visible

theorem returned (p : Parts) (h : Proofs p) {a x y}
    (ok : (published p).admitted a x) (emit : generation x)
    (produced : (published p).native a x = .done y)
    (only : generationOnly y) : IsReturn p a x y := by
  obtain ⟨r,got⟩ := Native.observation (cpu := p.machine) (a := a) (x := x) produced only.2
  obtain ⟨s,read,opts,original⟩ := h.settings a x y r ok emit produced got
  exact ⟨r,s,got,read,opts,original,h.dependencies a x y r ok emit produced got⟩

def Standalone (p : Parts) :=
  ∀ a x, (published p).admitted a x → generation x → p.contract.raw.valid a.platform x →
    ∃ y program, (published p).native a x = .done y ∧ generationOnly y ∧ IsReturn p a x y ∧
      p.contract.target a.platform ⟨y.files,y.settings⟩ = some program ∧
      Preserves p.contract.raw p.contract.odin a.platform x y

theorem direct (p : Parts) (h : Proofs p) : Standalone p := by
  intro a x allowed emit valid
  obtain ⟨_,_,y,_,_,_,_,produced,_,correct⟩ := Extent.completeRoute h.steps a x allowed valid
  have native : (implementation p).ordinary a x = .done y := by
    change (develop p).compiler.ordinary a x = _
    rw [((develop p).ground h.steps).shipped]; exact produced
  have delivered := (h.links.ordinary a x y allowed valid native).2
  rw [ite_eq_left (show x.argv.head? = some "transpile" from emit)] at delivered
  obtain ⟨program,read⟩ := (imageAccepted p.contract a.platform y).mp correct.valid
  exact ⟨y,program,produced,delivered,returned p h allowed emit produced delivered,read,correct⟩


-- Eliminate the execution model from the acceptance test. Read each
-- physical file at exit and give the resulting bytes to the target
-- semantics, with the entry printed by the process and the original
-- options. Never use the launch log to construct this image.
def collect (r : Native.Returned) (keys : List String) : Option Tree :=
  keys.mapM fun k => (r.disk k).map fun b => (k,b)

theorem readBack {r : Native.Returned} {tree}
    (present : ∀ k b, (k,b) ∈ tree → r.disk k = some b) :
    collect r (tree.map Prod.fst) = some tree := by
  induction tree with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨k,bytes⟩ := pair
    have here := present k bytes List.mem_cons_self
    have tail := ih fun n b h => present _ _ (List.mem_cons_of_mem _ h)
    simp only [collect,List.map_cons,List.mapM_cons,here,Option.map_some] at *
    rw [tail]
    rfl

theorem physical {p : Parts} (ok : Standalone p) {a x}
    (allowed : (published p).admitted a x) (emit : generation x)
    (valid : p.contract.raw.valid a.platform x) :
    ∃ y r session code, (published p).native a x = .done y ∧
      Native.ObservedFiles p.machine a x y r ∧ generationOnly y ∧
      Load.readOptions p.driver a.platform x = some session ∧
      r.lastLine = ThorFrontResolve.spelling (r.entry.name ++ "\n") ∧
      (∀ k ∈ r.entry.names, ∃ b, (k,b) ∈ y.files) ∧
      collect r (y.files.map Prod.fst) = some y.files ∧
      p.contract.target a.platform ⟨y.files,r.entry.prefix ++ requested session⟩ = some code ∧
      p.contract.target a.platform ⟨r.visible,r.entry.prefix ++ requested session⟩ = some code ∧
      Preserves p.contract.raw p.contract.odin a.platform x y := by
  obtain ⟨y,code,sent,only,⟨r,session,obs,inputs,settings,_,reads⟩,target,pres⟩ :=
    ok a x allowed emit valid
  have aligned : r.matches y := by
    obtain ⟨_,_,_,_,_,_,_,_,_,eq⟩ := obs
    exact eq
  obtain ⟨line,_,_,members,all⟩ := Native.bytes (Bool.and_eq_true_iff.mp aligned).1
  have actual : p.contract.target a.platform ⟨r.visible,y.settings⟩ = some code :=
    (Surface.identical (reader := p.contract.reader) reads).trans target
  rw [settings] at target actual
  exact ⟨y,r,session,code,sent,obs,only,inputs,line,members,readBack all,target,actual,pres⟩

-- Rejection must be an answer from a completed Odin read over the
-- user's filesystem. An aborted lookup and an absent log give none at
-- the outer level, which does not satisfy this statement.
theorem unusable {p : Parts} (h : Proofs p) {a x y}
    (allowed : (published p).admitted a x) (emit : generation x)
    (bad : p.contract.raw.rejects a.platform x)
    (got : (published p).native a x = .done y) :
    ∃ r session, Native.ObservedFiles p.machine a x y r ∧
      Load.readOptions p.driver a.platform x = some session ∧
      ThorShipReads.run (Surface.contents r.visible)
        (p.contract.reader a.platform (r.entry.prefix ++ requested session)) = some none := by
  obtain ⟨_,_,_,result⟩ := h.deferred a x allowed emit bad
  rw [got] at result
  change generationOnly y ∧ ¬p.contract.odin.valid a.platform y at result
  obtain ⟨r,session,obs,read,eq,_,covered⟩ := returned p h allowed emit got result.1
  obtain ⟨code,selected,disk⟩ := Surface.stable covered
  refine ⟨r,session,obs,read,?_⟩
  rw [← eq]
  cases code with
  | none => exact disk
  | some prog =>
    apply False.elim
    apply result.2
    refine (imageAccepted ..).mpr ⟨prog,?_⟩
    change (ThorShipReads.run (Surface.contents y.files) (p.contract.reader a.platform y.settings)).join = _
    rw [selected]; rfl

theorem diskBehavior {p : Parts} (ok : Standalone p) {a x src}
    (allowed : (published p).admitted a x) (emit : generation x)
    (read : p.contract.source a.platform x = .accepts src) :
    ∃ y r session dst, (published p).native a x = .done y ∧
      Native.ObservedFiles p.machine a x y r ∧ generationOnly y ∧
      Load.readOptions p.driver a.platform x = some session ∧
      ThorShipReads.run (Surface.contents r.visible)
        (p.contract.reader a.platform (r.entry.prefix ++ requested session)) = some (some dst) ∧
      Execution.Same src dst y := by
  have valid : p.contract.raw.valid a.platform x := by
    change (p.contract.source a.platform x).accepted
    rw [read]; trivial
  obtain ⟨y,code,sent,only,⟨r,session,obs,request,equality,_,reads⟩,target,pres⟩ :=
    ok a x allowed emit valid
  refine ⟨y,r,session,code,sent,obs,only,request,?_,(Execution.exactMeaning read target).mp pres⟩
  obtain ⟨v,left,right⟩ := Surface.stable reads
  change (ThorShipReads.run (Surface.contents y.files) (p.contract.reader a.platform y.settings)).join =
    some code at target
  rw [left] at target
  change v = some code at target
  rw [← equality,right,target]

-- A warning in a *different* command cannot salvage invalid generation.
-- One failing valid request is enough to disprove the desired statement.
theorem mismatch {p : Parts} {a x y} (allowed : (published p).admitted a x)
    (emit : generation x) (valid : p.contract.raw.valid a.platform x)
    (produced : (published p).native a x = .done y)
    (invalid : p.contract.target a.platform (imageOf y) = none) : ¬Standalone p := by
  intro h
  obtain ⟨_,_,sent,_,_,read,_⟩ := h a x allowed emit valid
  rw [produced] at sent
  cases sent
  unfold imageOf at invalid
  rw [invalid] at read
  contradiction

theorem completeStatement (p : Parts) (proof : Proofs p) :
    Standalone p ∧ CheckedDelivery p.contract.raw (published p) ∧
    ∀ t ∈ Register.registered, justifiesTicket p t :=
  ⟨direct p proof,root p proof⟩

end Production.Scaffold
