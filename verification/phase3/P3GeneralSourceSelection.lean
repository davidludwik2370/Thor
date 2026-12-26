import P3GeneralSourceInput

namespace Production.Standard.General.Source.Raw
open PartC (Platform Input)
open ThorShipReads (World)
set_option autoImplicit false

variable {p : Platform} {i j : Origins.Prepared} {w : World} {fs : Files}

-- A partially read graph may contain a perfectly good entry file.
-- Only an exhausted frontier can produce a source interpretation.
theorem closed (ok : read w p i = some fs) :
    ∃ img q, config p i = some img ∧
      Physical.Walked w (follow p i img) i.root q ∧ q.pending = [] ∧
      parse {img with disk := q.sources} q.sources = some fs := by
  simp only [read,finish,guard,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨img,cfg,q,walk,_,empty,done⟩ := ok
  exact ⟨img,q,cfg,(Discovery.reached.mp walk).1,by split at empty <;> simp_all,done⟩

theorem original {u t} (ok : read w p i = some fs) (mem : (u,t) ∈ fs) :
    Load.observed w u.file ∧ Frontend.packet u false = some (packet (u,t)) ∧
      ThorFrontRoles.Ordered (ThorFrontResolve.rows (packet (u,t)).input) := by
  obtain ⟨img,q,_,path,_,parsed⟩ := closed ok
  have atSource := (FileRules.selected (filesExact parsed) u).mp
    (List.mem_map_of_mem (f := Prod.fst) mem)
  have syntaxRead := syntaxExact {img with disk := q.sources} q.sources
  rw [parsed,Option.map_some] at syntaxRead
  have selected := (Syntax.members syntaxRead.symm (u.file,packet (u,t))).mp
    (List.mem_map_of_mem (f := fun f : Page => (f.1.file,packet f)) mem)
  obtain ⟨v,hit,valid⟩ := (Syntax.atFile selected.2).2
  cases Option.some.inj (Option.some.inj (hit.symm.trans atSource.2))
  exact ⟨Load.eachRead path _ atSource.1,valid,Frontend.nodesBeforeChildren valid⟩

private theorem flags {c : Argv.Command} (h : Requests.executable c) :
    (Requests.project c).flagsForSelection = c.flagsForSelection := by
  simp only [Requests.executable,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false] at h
  apply List.filter_congr
  intro flag inside
  have no : flag.startsWith "-build-mode:" = false := by
    apply String.startsWith_string_eq_false_iff.mpr
    rintro ⟨tail,prefixEq⟩
    have clash := h.2 flag inside
    rw [← prefixEq] at clash
    exact clash rfl
  simp [no]

theorem projected (p : Platform) (i : Origins.Prepared) (h : Requests.executable i.command) :
    config p {i with command := Requests.project i.command} = config p i := by
  have testing : (i.command.action == .test) = false := by
    simp only [Requests.executable,Bool.and_eq_true] at h
    cases act : i.command.action <;> simp [act] at h ⊢
  simp only [config,flags h,Imports.setup,ThorShipInput.config,ThorShipInput.targets,testing]
  rfl

theorem sourceKey (w : World) (p : Platform) (i : Origins.Prepared)
    (h : Requests.executable i.command) :
    read w p (Requests.key (Reviewed.canonical i)) = read w p i := by
  rw [Requests.normalize h,read,projected _ _ h]
  rfl

theorem sameRequest (w : World) (p : Platform) (same : Requests.Same i j) :
    read w p i = read w p j := by
  rw [← sourceKey w p i same.1,← sourceKey w p j same.2.1,
    Requests.normalize same.1,Requests.normalize same.2.1,same.2.2]

end Production.Standard.General.Source.Raw
