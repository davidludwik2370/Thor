import P3GeneralContexts

namespace Production.Standard.General.Source
open PartC
set_option autoImplicit false
variable {α : Type}

-- An occurrence is retained after compile-time selection. It need not
-- run on any particular execution. Search children even below a
-- short-circuit or a branch not taken by the example.
inductive Uses (atSite : Occurrence) : Node α → Prop where
  | here {f children} : Uses atSite (.apply atSite f children)
  | child {site f children child} : child ∈ children → Uses atSite child →
      Uses atSite (.apply site f children)

def lookup (s : Rules α) (site : Occurrence) :=
  if native site s.compatible then s.odin site else s.thor site

def overlap (s t : Rules α) (tree : Node α) :=
  ∀ site, Uses site tree → ∃ a b, lookup s site = some a ∧ lookup t site = some b ∧ identical a b

theorem symmetry {a b : Fragment α} (same : identical a b) : identical b a :=
  ⟨fun xs ys => (same.1 xs ys).symm, fun es => (same.2 es).symm⟩

theorem chain {a b c : Fragment α} (ab : identical a b) (bc : identical b c) :
    identical a c :=
  ⟨fun xs ys => (ab.1 xs ys).trans (bc.1 xs ys), fun es => (ab.2 es).trans (bc.2 es)⟩

variable {s t : Rules α} {tree : Node α}

theorem everySite {site} (ok : Checked s.compatible s.odin s.thor tree)
    (used : Uses site tree) : ∃ f, lookup s site = some f := by
  induction used with
  | here =>
    cases ok with
    | node linked _ =>
      obtain ⟨_,f,yes,_⟩ := linked
      exact ⟨f,yes⟩
  | child mem _ ih =>
    cases ok with | node _ all => exact ih (all _ mem)

theorem reviewed {site : Occurrence} {id}
    (ok : Checked s.compatible s.odin s.thor tree) (used : Uses site tree)
    (role : site.rule = .extension id) : site.source ≠ .odin ∧ id ∈ ruleIds := by
  induction used with
  | here =>
    cases ok with
    | node linked _ =>
      have yes := linked.1
      simpa [admissible,role,List.contains_iff_mem] using yes
  | child mem _ ih =>
    cases ok with | node _ all => exact ih (all _ mem)

-- Agreement on unused nodes is unnecessary. Agreement on all
-- selected results but no agreement on operand packs is insufficient.
theorem transport (ok : Checked s.compatible s.odin s.thor tree)
    (same : overlap s t tree) : Checked t.compatible t.odin t.thor tree := by
  induction ok with
  | @node site f cs linked _ ih =>
    obtain ⟨a,b,ha,hb,equivalent⟩ := same site .here
    obtain ⟨admitSite,c,hc,agrees⟩ := linked
    have eq : a = c := Option.some.inj (ha.symm.trans hc)
    subst c
    refine .node ⟨admitSite,b,hb,chain (symmetry equivalent) agrees⟩ ?_
    intro child member
    exact ih child member fun _ occurrence => same _ (.child member occurrence)

theorem lift {b domain} (start : Prepared s domain b)
    (same : ∀ c v, b c = some v → overlap s t v) :
    Prepared t domain b := by
  refine ⟨start.exactDomain,?_⟩
  intro c v member
  obtain ⟨out,built,typed⟩ := start.all _ _ member
  exact ⟨out,transport (s := s) built (same c v member),typed⟩

theorem across {b domain} (start : Prepared s domain b)
    (same : ∀ c v, b c = some v → overlap s t v)
    (p : Control.Project α) (api : Public) (req : Context → Observation → Prop)
    (w : ThorShipReads.World) (effects : List Effect) :
    Flow.resolve w effects ((selectAll p t b).plan api req) =
      some (.valid (Flow.behavior (selectAll p s b).machine api req effects)) ∧
      Flow.memory (selectAll p s b).machine = Flow.memory (selectAll p t b).machine := by
  rw [agreeAll (lift start same),agreeAll start]
  exact ⟨rfl,rfl⟩

theorem gap {b : Entries α} {domain site c} (entry : b c = some tree) (path : Uses site tree)
    (missing : lookup s site = none) : ¬Prepared s domain b := by
  intro ok
  obtain ⟨_,checked,_⟩ := ok.all _ _ entry
  obtain ⟨_,hit⟩ := everySite (s := s) checked path
  rw [missing] at hit
  contradiction

end Production.Standard.General.Source
