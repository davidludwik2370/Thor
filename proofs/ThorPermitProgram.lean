import ThorPermitGraph

/- Mandatory judgment before erasure. Both success and a precise first
   rejection are independent of runtime assertion and bounds policies.
   Those policies still control runtime behavior in the 8.7 histories. -/
namespace ThorPermitProgram
open ThorPermitGraph
open ThorElabProgram
open ThorElabSpecialize (address resolves)
open ThorInvokeProgram (prepare compile findCode emit resolve)
open ThorInvokeHistory (observe run Completes Diverges Stable)
open ThorInvokeLink (scalar)
open ThorPermitFlow (Issue promotes)
open ThorElabLayout (ABI)
open ThorElabFields (Table Decl)
open ThorTyped (Config)
set_option maxHeartbeats 3000000

def build (native : Bool) (db : Catalog) (sh : ThorPermitAccess.Shapes)
    (ns : List Node) (abi : ABI) (t : Table) (types : List Decl) (q : Request) :=
  match check db sh ns with
  | some e => Except.error e
  | none => Except.ok (program native abi t types (instances ns) q)

theorem mandatory {db sh ns} (bad : ¬ Valid db sh ns) :
    ∃ issue, check db sh ns = some issue ∧
    ∀ native abi t types q, build native db sh ns abi t types q = .error issue := by
  cases found : check db sh ns with
  | none => exact (bad ((decision ..).mp found)).elim
  | some e => exact ⟨e,rfl,fun _ _ _ _ _ => by simp [build,found]⟩

theorem accepted (db sh ns abi t types q image) :
    build true db sh ns abi t types q = .ok (some image) ↔
      Valid db sh ns ∧ program false abi t types (instances ns) q = some image := by
  cases found : check db sh ns <;> simp [build,found,← decision,elaboration]

theorem installMode {abi t r d k p}
    (hit : install abi t r d = some (k,p)) :
    p.header.promoted = (d.spec.abi.pureFn && d.ownsResult) := by
  simp only [install,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at hit
  obtain ⟨_,_,_,_,_,rfl⟩ := hit
  rfl

theorem selected {db sh ns abi t types prog k s}
    (ok : Valid db sh ns)
    (built : link true abi t types (instances ns) = some prog)
    (addr : address (registry (instances ns)) s = some k) :
    ∃ d ∈ ns, ∃ a p, d.code.spec = s ∧ db s.abi.contract = some a ∧
      findCode k (compile (fun _ => id) prog) = some (emit (fun _ => id) p) ∧
      p.body = d.code.body ∧ p.header.profile = s.abi ∧
      p.header.promoted = (s.abi.pureFn && promotes a) ∧
      ∀ b ∈ d.exits, ThorPermitFlow.Legal (context sh d a b) b.path := by
  simp only [link,bind,Option.bind_eq_some_iff] at built
  obtain ⟨_,_,_,_,ready⟩ := built
  obtain ⟨p,hit⟩ := present ready (ThorElabSpecialize.registered.mp addr).1 addr
  obtain ⟨inst,m,done⟩ := contains ready hit
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,decl,_,mode,_,paths,_⟩ := ok.node _ mem
  obtain ⟨x,y,z⟩ := targetOf done
  have eq := Option.some.inj (x.symm.trans (resolves addr))
  subst s
  exact ⟨d,mem,a,p,rfl,decl,by rw [ThorInvokeProgram.dispatch,hit]; rfl,z,y,
    by rw [installMode done,mode],paths⟩

theorem entry {r q c xs} (ok : start true r q = some (c,xs)) :
    ∃ k s, c.dest = .direct k ∧ c.profile = s.abi ∧ address r s = some k := by
  simp only [start,ThorElabCall.direct,ThorElabCall.call,bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,⟨k,addr,_,_,_,_,_,_,_,_,rfl⟩,_,_,rfl,rfl⟩ := ok
  exact ⟨k,_,rfl,rfl,addr⟩

theorem composition {db sh ns abi t types q prog c xs}
    (legal : Valid db sh ns)
    (src : program false abi t types (instances ns) q = some (prog,c,xs)) (lib w) :
    build true db sh ns abi t types q = .ok (some (prog,c,xs)) ∧
    (∃ k d a p, d ∈ ns ∧ c.dest = .direct k ∧
      db c.profile.contract = some a ∧ p.header.profile = c.profile ∧
      p.header.promoted = (c.profile.pureFn && promotes a) ∧
      findCode k (compile (fun _ => id) prog) = some (emit (fun _ => id) p) ∧
      p.body = d.code.body ∧
      ∀ b ∈ d.exits, ThorPermitFlow.Legal (context sh d a b) b.path) ∧
    let a := observe (scalar false lib) lib prog c xs w
    let b := run (scalar true lib) lib (compile (fun _ => id) prog) (prepare c) xs w
    b = a ∧ Stable b ∧ (∀ r, Completes b r ↔ Completes a r) ∧
      (Diverges b ↔ Diverges a) ∧ (Diverges b ↔ ¬ ∃ r, Completes b r) := by
  obtain ⟨built,same⟩ := ThorElabProgram.composition src lib w
  refine ⟨(accepted ..).mpr ⟨legal,src⟩,?_,same⟩
  simp only [program,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at built
  obtain ⟨_,image,⟨call,args⟩,launch,eq⟩ := built
  cases eq
  obtain ⟨k,s,dest,profile,addr⟩ := entry launch
  obtain ⟨d,m,a,p,_,decl,find,body,head,mode,paths⟩ := selected legal image addr
  exact ⟨k,d,a,p,m,dest,by rw [profile]; exact decl,head.trans profile.symm,
    by rw [profile]; exact mode,find,body,paths⟩

-- A pure return cannot satisfy an owner obligation by consuming an
-- input. Derive the status of every parameter and returned field from
-- the installed interface and the checked normal path.
open ThorPermitContract (admit conforms checked Line Exit owned transfers)
open ThorPermitSession (Returns authorized publish live owner continued Inventory caller resume)
open ThorPermitFlow (required normal)
open ThorPermitOwners (untag unpack)

theorem borrowed {c p z} (done : Returns c p z) (pure : c.pureFn)
    (sig : ThorPermitFlow.signature c.pureFn c.contract) :
    (∀ x ∈ z.args, x.perm = .read ∧ x.finish = .retain ∧
      ThorRegions.Valid (publish c.heap z) x.ref) ∧
    required z = z.results.map ThorPermitContract.Result.ref := by
  have evidence := authorized done
  have decl := evidence
  simp only [admit,conforms,Bool.and_eq_true,decide_eq_true_eq] at decl
  have align := decl.1.1.1.1.1.1.1
  simp only [ThorPermitFlow.signature,pure,← align.1.2,← align.2,
    Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_map,List.all_eq_true,
    decide_eq_true_eq,Function.comp_def] at sig
  have args (x : Line) (mem : x ∈ z.args) :
      x.perm = .read ∧ x.finish = .retain ∧ ThorRegions.Valid (publish c.heap z) x.ref := by
    have read := sig.2.1 x mem
    have path := checked evidence mem
    simp only [ThorContracts.check,Bool.and_eq_true] at path
    have exit : x.finish = .retain := by
      have ending := path.1.1.2
      simp only [Line.path,read,ThorContracts.matchesEnd] at ending
      exact of_decide_eq_true ending
    exact ⟨read,exit,(live done mem).mpr exit⟩
  refine ⟨args,?_⟩
  have none : transfers z.args = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨x,m,h⟩ := List.mem_filterMap.mp hv
    simp [(args x m).2.1] at h
  have all := sig.2.2
  simp [required,none,owned]
  generalize z.results = rs at all ⊢
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at all
    simp [all.1,ih all.2]

theorem handoff {db sh ns d b s z vs} (ok : Valid db sh ns)
    (mem : d ∈ ns) (branch : b ∈ d.exits) (pure : d.code.spec.abi.pureFn)
    (exit : normal b.path = some (s,z)) (inv : Inventory b.heap vs)
    (tickets : caller vs z) (firstId : Nat) :
    Inventory (publish b.heap z) (resume vs z) ∧
    (∀ x ∈ z.args, x.finish = .retain ∧ ThorRegions.Valid (publish b.heap z) x.ref) ∧
    ∃ g inputs t, ThorPermitFlow.run {} (ThorPermitFlow.schedule b.path []) = some g ∧
      unpack g.stock (untag g.result) = some t ∧
      ThorPermitOwners.route true g.stock.issued [] inputs (z.results.map ThorPermitContract.Result.ref) ∧
      let dst := ThorStorage.promote (ThorPermitOwners.mask inputs firstId) t firstId
      ThorStorage.flatten dst = t ∧ ThorPermitOwners.marks dst = ThorPermitOwners.flags [] inputs ∧
      (ThorStorage.roots dst).Nodup ∧ (ThorStorage.roots dst).length = z.results.length := by
  obtain ⟨a,decl,done,_⟩ := effects ok mem branch exit
  obtain ⟨a',decl',fit,_⟩ := ok.node d mem
  have same := Option.some.inj (decl.symm.trans decl')
  subst a'
  simp only [fits,Bool.and_eq_true] at fit
  obtain ⟨args,all⟩ := borrowed done pure fit.1.1.1
  obtain ⟨g,inputs,t,ran,real,route,flat,marks,nd,len,_⟩ :=
    ThorPermitFlow.promoted done.legal pure exit firstId
  obtain ⟨g',ran',good,_⟩ := ThorPermitFlow.lowering done.legal
  cases Option.some.inj (ran.symm.trans ran')
  exact ⟨(continued done inv tickets).1,fun x m => (args x m).2,
    g,inputs,t,ran,ThorPermitOwners.untagged good real,by rw [← all]; exact route,flat,marks,nd,by simpa [all] using len⟩

end ThorPermitProgram
