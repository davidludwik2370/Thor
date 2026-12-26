import ThorFrontDiscovery

/- Compose discovery with binding, nested generic inference and overload
   selection. File indices count inactive parser rows. Only an active
   header may introduce a symbol, an import, or a call site. -/
namespace ThorFrontGraph
open ThorFrontWalk ThorFrontDiscovery ThorFrontFiles ThorFrontInfer ThorFrontDispatch
open ThorFrontRead (Justified)

-- Each use of an inferred type has a producer earlier in this body.
-- The producer must have at least one winner and all its winners must
-- agree on the type used, even across intervening sibling calls.
def Supplied (f : Flags) (ds : List Definition) (pkg : String)
    (prior : List Call) (k : String) (ty : Ty) :=
  ∃ c ∈ prior, c.save = some k ∧
    ∃ d, lookup f ⟨c.pos.1,c.qualifier.getD pkg,c.name,c.qualifier.isSome⟩ ds = some d ∧
      select (members f ds d) c.args ≠ [] ∧
      ∀ win ∈ select (members f ds d) c.args, win.result = ty

def Aligned (r : Actual → Actual → Prop) : List Actual → List Actual → Prop
  | [],[] => True
  | a::xs,b::ys => r a b ∧ Aligned r xs ys
  | _,_ => False

def Dependencies (f : Flags) (ds : List Definition) (pkg : String) :
    List Call → List Call → List Call → Prop
  | _,[],[] => True
  | prior,x::xs,y::ys =>
    (∃ args, y = {x with args := args} ∧
      Aligned (fun a b : Actual => match a.ty with
        | .prior k => b.site = a.site ∧ b.label = a.label ∧ b.spread = a.spread ∧ Supplied f ds pkg prior k b.ty
        | _ => b = a) x.args args) ∧
    Dependencies f ds pkg (y::prior) xs ys
  | _,_,_ => False

theorem dependencies {f ds pkg raw typed}
    (h : flow f ds pkg [] raw = some typed) :
    Dependencies f ds pkg [] raw typed := by
  suffices aux : ∀ (xs : List Call) (env : Params) (prev ys : List Call),
      (∀ k ty, env.lookup k = some ty → Supplied f ds pkg prev k ty) →
      flow f ds pkg env xs = some ys → Dependencies f ds pkg prev xs ys from
    aux raw [] [] typed (by simp) h
  intro xs
  induction xs with
  | nil =>
    intro env prev ys known ok
    cases ok
    trivial
  | cons x xs ih =>
    intro env prev ys known ok
    simp only [flow,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨args,ha,step⟩ := ok
    have expanded : ∃ next tail,
        (match x.save with
          | none => next = env
          | some k => ∃ res, inferLocal f ds pkg {x with args := args} = some res ∧ next = (k,res)::env) ∧
        flow f ds pkg next xs = some tail ∧ ys = {x with args := args}::tail := by
      cases saved : x.save with
      | none =>
        simp only [saved,Option.bind_eq_some_iff] at step
        obtain ⟨_,eq,tail,rest,out⟩ := step
        cases eq
        cases out
        exact ⟨env,tail,rfl,rest,rfl⟩
      | some key =>
        simp only [saved,Option.bind_eq_some_iff] at step
        obtain ⟨_,_,res,got,_,eq,tail,rest,out⟩ := step
        cases eq
        cases out
        exact ⟨_,tail,⟨res,got,rfl⟩,rest,rfl⟩
    clear step
    obtain ⟨next,tail,hn,rest,out⟩ := expanded
    cases out
    let c := {x with args := args}
    refine ⟨⟨args,rfl,?_⟩,ih next (c::prev) tail ?_ rest⟩
    · clear hn rest
      generalize x.args = actuals at ha ⊢
      induction actuals generalizing args with
      | nil => cases ha; trivial
      | cons a more step =>
        simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at ha
        obtain ⟨b,hb,bs,nextArgs,eq⟩ := ha
        cases eq
        refine ⟨?_,step bs nextArgs⟩
        cases t : a.ty <;> simp [fill,t,Option.bind_eq_some_iff] at hb ⊢
        all_goals try exact hb.symm
        obtain ⟨ty,look,rfl⟩ := hb
        exact ⟨rfl,rfl,rfl,known _ _ look⟩
    · intro k ty look
      have old (prevKey : env.lookup k = some ty) : Supplied f ds pkg (c::prev) k ty := by
        obtain ⟨p,mem,proof⟩ := known k ty prevKey
        exact ⟨p,List.mem_cons_of_mem _ mem,proof⟩
      cases saved : x.save with
      | none => simp [saved] at hn; subst next; exact old look
      | some key =>
        simp only [saved] at hn
        obtain ⟨res,got,eq⟩ := hn
        cases eq
        by_cases same : k = key
        · subst k
          simp at look
          subst ty
          exact ⟨c,by simp,saved,consensus got⟩
        · exact old (by simpa [List.lookup,show (k == key) = false by simp [same]] using look)


def packages (img : Image) (root : String) :=
  discover (graph img) root (files img).length

theorem finite {img root}
    (available : ∀ p, Reached (graph img) root p → (packageAt img p).isSome) :
    ∃ out, packages img root = some out := by
  have present : ∀ p, Reached (graph img) root p →
      p ∈ (files img).map Entry.dir ∧ (graph img p).isSome := by
    intro p h
    obtain ⟨hs,ok⟩ := Option.isSome_iff_exists.mp (available p h)
    refine ⟨?_,by simp [graph,ok]⟩
    have nonempty : listing img p ≠ [] := by
      intro empty
      simp [packageAt,empty,guard,Alternative.failure] at ok
    obtain ⟨e,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨m,eq,_⟩ := listed.mp mem
    exact List.mem_map.mpr ⟨e,m,eq⟩
  simpa [packages] using total _ present

def headers (img : Image) (dirs : List String) :=
  (dirs.mapM (packageAt img)).map List.flatten

theorem origin {img root dirs hs h} (walked : packages img root = some dirs)
    (loaded : headers img dirs = some hs) :
    h ∈ hs ↔ ∃ e ∈ files img, Reached (graph img) root e.dir ∧
      sourceName e.name = true ∧ inspect img e = some h := by
  obtain ⟨_,closed,all⟩ := exactDirs walked
  obtain ⟨groups,hg,rfl⟩ := Option.map_eq_some_iff.mp loaded
  constructor
  · intro mem
    obtain ⟨rows,m,r⟩ := List.mem_flatten.mp mem
    obtain ⟨dir,found,ok⟩ := (ThorFrontPackage.image hg rows).mp m
    obtain ⟨e,he,eq,src,seen⟩ := (member ok).mp r
    exact ⟨e,he,eq.symm ▸ (all dir).mp found,src,seen⟩
  · rintro ⟨e,he,r,src,seen⟩
    have found := (all e.dir).mpr r
    obtain ⟨_,existsRows,_⟩ := closed e.dir found
    obtain ⟨rows,ok,_⟩ := Option.map_eq_some_iff.mp existsRows
    exact List.mem_flatten.mpr ⟨rows,(ThorFrontPackage.image hg _).mpr ⟨_,found,ok⟩,
      (member ok).mpr ⟨e,he,rfl,src,seen⟩⟩

def readHeader (h : Header) (file : Nat) : Option (List Definition) := do
  if !h.active then return []
  let names := h.imports.filterMap fun edge =>
    if edge.alias == "_" then none else some (edge.alias,edge.dir)
  guard (decide (names.map Prod.fst).Nodup)
  let (ds,[]) ← ThorFrontRead.defs file h.source.dir names h.localOnly
    (h.body.length+1) [] h.body | none
  return ds

theorem omitted {h : Header} (off : h.active = false) (i) :
    readHeader h i = some [] := by simp [readHeader,off]

def declarations (hs : List Header) :=
  (hs.zipIdx.mapM fun (h,i) => readHeader h i).map List.flatten

theorem activeOnly {hs ds d} (read : declarations hs = some ds) (hd : d ∈ ds) :
    ∃ h i group, (h,i) ∈ hs.zipIdx ∧ h.active = true ∧
      readHeader h i = some group ∧ d ∈ group := by
  obtain ⟨groups,hg,rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨items,m,r⟩ := List.mem_flatten.mp hd
  obtain ⟨⟨h,i⟩,mem,ok⟩ := (ThorFrontPackage.image hg _).mp m
  refine ⟨h,i,items,mem,?_,ok,r⟩
  cases state : h.active with
  | true => rfl
  | false =>
    change readHeader h i = some items at ok
    rw [omitted state] at ok
    cases ok
    contradiction

-- A selected or wildcard import is a fallback for unqualified calls.
-- Native lookup tests local and package declarations before selections.
def eligible (f : Flags) (ds : List Definition) (c : Call) (edge : Edge) :=
  (edge.opened || edge.picks.contains c.name) &&
    (lookup f ⟨c.pos.1,edge.dir,c.name,true⟩ ds).isSome

def qualify (f : Flags) (ds : List Definition) (pkg : String)
    (edges : List Edge) (c : Call) :=
  if c.qualifier.isSome || (lookup f ⟨c.pos.1,pkg,c.name,false⟩ ds).isSome then c
  else {c with qualifier := (edges.find? (eligible f ds c)).map Edge.dir}

theorem localFirst {f ds pkg c edges d}
    (h : lookup f ⟨c.pos.1,pkg,c.name,false⟩ ds = some d) :
    qualify f ds pkg edges c = c := by simp [qualify,h]

theorem promoted {f ds pkg edges c q} (plain : c.qualifier = none)
    (got : (qualify f ds pkg edges c).qualifier = some q) :
    lookup f ⟨c.pos.1,pkg,c.name,false⟩ ds = none ∧
    ∃ edge ∈ edges, edge.dir = q ∧ (edge.opened = true ∨ c.name ∈ edge.picks) ∧
      ∃ d, lookup f ⟨c.pos.1,q,c.name,true⟩ ds = some d := by
  unfold qualify at got
  split at got
  · simp [plain] at got
  · rename_i absent
    obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp got
    have selected := List.find?_some found
    simp [eligible,Option.isSome_iff_exists] at selected
    exact ⟨by simpa [plain] using absent,e,List.mem_of_find?_eq_some found,rfl,selected⟩

def resolve (hs : List Header) (f : Flags) (ds : List Definition) :=
  ds.map fun d =>
    let imports := (hs[d.site.1]?.map Header.imports).getD []
    let fixCall := qualify f ds d.pkg imports
    match d.payload with
    | .body ps cs => {d with payload := Kind.body ps (cs.map fixCall)}
    | .proc sig cs => {d with payload := Kind.proc sig (cs.map fixCall)}
    | .group _ => d

def filesOf (hs : List Header) :=
  hs.map fun h => (h.source.dir ++ "/" ++ h.source.name,h.active)

-- The native parser enumerates call nodes in source order. The reader
-- computes types from children upwards. Reorder only the observations.
def report (ds : List Definition) (f : Flags) :=
  ordered (run f ds) fun a b => a.callSite.1 < b.callSite.1 || (a.callSite.1 == b.callSite.1 && a.callSite.2 ≤ b.callSite.2)

theorem allCalls (ds f) : (report ds f).Perm (run f ds) := reordered _ _

abbrev Report := List (String × Bool) × List Observation

def replay (img : Image) (root : String) (f : Flags) : Option Report := do
  guard (valid img)
  let dirs ← packages img root
  let hs ← headers img dirs
  let raw ← declarations hs
  let ds := resolve hs f raw
  guard (complete f ds)
  return (filesOf hs,report ds f)

def accepts (img root f) (r : Report) := decide (replay img root f = some r)

theorem certificate {img root f r} (ok : accepts img root f r = true) :
    ∃ dirs hs raw, packages img root = some dirs ∧
      dirs.Nodup ∧ (∀ p, p ∈ dirs ↔ Reached (graph img) root p) ∧
      headers img dirs = some hs ∧ r.1 = filesOf hs ∧ declarations hs = some raw ∧
      let ds := resolve hs f raw
      complete f ds = true ∧ r.2 = report ds f ∧
      (∀ d ∈ ds, active f d.path = true → ∃ typed,
        flow f ds d.pkg [] (bodyCalls d.payload) = some typed ∧
        Dependencies f ds d.pkg [] (bodyCalls d.payload) typed) ∧
      ∀ o ∈ r.2, ∀ plan ∈ o.plans, Justified ds f o plan := by
  simp only [accepts,decide_eq_true_eq] at ok
  simp only [replay,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,dirs,walked,hs,loaded,raw,parsed,_,done,eq⟩ := ok
  cases eq
  obtain ⟨nd,_,exactly⟩ := exactDirs walked
  have validFlow : complete f (resolve hs f raw) = true := by
    by_cases h : complete f (resolve hs f raw) = true
    · exact h
    · simp [guard,h,Alternative.failure] at done
  refine ⟨dirs,hs,raw,walked,nd,exactly,loaded,rfl,parsed,validFlow,rfl,?_,?_⟩
  · intro d hd onBranch
    have running := List.all_eq_true.mp validFlow d hd
    simp only [resolved,onBranch,ite_true] at running
    obtain ⟨out,eq⟩ := Option.isSome_iff_exists.mp running
    exact ⟨out,eq,dependencies eq⟩
  · intro o mem p win
    exact ThorFrontRead.linked ((allCalls _ _).mem_iff.mp mem) win

theorem changed {img root f r other} (ok : accepts img root f r = true)
    (diff : other ≠ r) : accepts img root f other = false := by
  simp only [accepts,decide_eq_true_eq] at ok
  simp [accepts,ok,Ne.symm diff]

end ThorFrontGraph
