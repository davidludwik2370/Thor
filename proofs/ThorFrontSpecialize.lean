import ThorCallInput
import ThorFrontInstances
import ThorFrontGraph

/- Compare all executable call sites in the scalar graph with resolver
   observations. The native resolver reports the formal for an indirect
   call. Verify the lexical link at the argument separately, including
   when one procedure forwards a callback parameter to another. -/
namespace ThorFrontSpecialize
open ThorInput (Token Tokens Bytes word)
open ThorCallParse (File Header)
open ThorCalls
open ThorFrontDispatch (Observation Selected)
open ThorFrontFiles (Location)

abbrev Links := List (Nat × Location)

structure Report where
  plain : List Observation
  wide : List Observation
  narrow : List Observation
  links : Links
  deriving DecidableEq, Repr

def context (r : Report) : Option Kind → List Observation
  | none => r.plain
  | some .wide => r.wide
  | some .narrow => r.narrow

def render : Kind → String
  | .wide => "int"
  | .narrow => "i32"

def substitution (c : Option Kind) :=
  c.toList.map fun t => ("T",render t)

def signature (ts : Tokens) (h : Header) :=
  ts.filter fun t => h.kindPos ≤ t.pos && t.pos < h.brace

def formal (ts : Tokens) (h : Header) : Option (Nat × Nat) := do
  let .handler name _ _ := h.decl.extra | none
  let sig := signature ts h
  let n ← sig.find? (·.text == name)
  let q ← sig.find? fun t => n.pos < t.pos && (t.text == word "proc" || t.text == word "fn")
  return (n.pos,q.pos)

-- A group occurrence must name the group symbol even though a
-- selected plan refers to one of the individual procedures.
def symbol (file : File) (ts : Tokens) (name : Bytes) (chosen : ThorCalls.Decl) : Option Nat := do
  if name == chosen.name then return chosen.id
  let members ← file.groups.lookup name
  guard (members.contains chosen.name)
  return (← ts.find? fun t => t.text == name &&
    (ts.find? (fun a => a.pos > t.pos)).any (·.text == word ":")).pos

def binding (file : File) (ts : Tokens) (h : Header) (owner target : Key)
    (arg : Token) : Option Links := do
  let some value := target.callback | none
  if arg.text == word "nil" then
    guard value.isNone
    return []
  if let .handler n _ _ := h.decl.extra then
    if arg.text == n then
      guard (owner.callback == target.callback)
      return [(arg.pos,(0,(← formal ts h).1))]
  let id ← value
  let proc ← file.headers.find? (·.decl.id == id)
  return [(arg.pos,(0,← symbol file ts arg.text proc.decl))]

def actuals (ts : Tokens) (s : Span) : Option (Option Token × Option Nat) := do
  match ts.filter (fun a => s.argEnd ≤ a.pos && a.pos < s.close) with
  | [] => return (none,none)
  | [_,v] | [_,_,_,v] => return (some v,none)
  | [_,v,_,_,_,ty] => return (some v,some ty.pos)
  | _ => none

structure Need where
  input : Option Kind
  row : Observation
  refs : Links

def expected (file : File) (ts : Tokens) (s : Site) : Option Need := do
  let owner ← file.headers.find? (·.decl.id == s.owner.id)
  let ctx := if owner.decl.input == .param then some s.owner.input else none
  let [(_,ty)] := s.results | none
  let args := [[(0,s.span.argStart)]]
  let pos := (0,s.span.start)
  if s.indirect then
    let (sym,proc) ← formal ts owner
    let plan : Selected := ⟨(0,proc),substitution ctx,args⟩
    return ⟨ctx,⟨pos,some (0,sym),[plan],render ty⟩,[]⟩
  let target ← s.selected
  let h ← file.headers.find? (·.decl.id == target.id)
  guard h.opts.metadata.isNone
  let call ← ts.find? (·.pos == s.span.start)
  let sym ← symbol file ts call.text h.decl
  let (arg,overridePos) ← actuals ts s.span
  let extra := arg.map Token.pos <|> s.lifted
  let refs ← if target.callback.isSome then do
      if let some a := arg then binding file ts owner s.owner target a
      else
        guard (s.lifted.isSome && target.callback == some s.lifted)
        pure []
    else pure []
  let dep ← if h.decl.typeDefault then do
      let ti ← (signature ts h).find? (·.text == word "ti")
      pure [overridePos.getD ti.pos]
    else pure []
  let subst := substitution (if h.decl.input == .param then some target.input else ctx)
  let bindings := (target.dependent.toList.map fun r => ("R",render r)) ++ subst
  let plan : Selected := ⟨(0,h.kindPos),bindings,args ++ (extra.toList ++ dep).map fun a => [(0,a)]⟩
  return ⟨ctx,⟨pos,some (0,sym),[plan],render ty⟩,refs⟩

def matchesNeed (r : Report) (n : Need) :=
  decide (((context r n.input).filter fun a => a.callSite == n.row.callSite) = [n.row]) &&
  n.refs.all fun ref => decide ((r.links.filter fun a => a.1 == ref.1) = [ref])

def observed (file : File) (ts : Tokens) (r : Report) (s : Site) :=
  (expected file ts s).any (matchesNeed r)

-- The resolver also emits type conversions (without a call plan),
-- default expressions in signatures and standalone type queries. Only
-- body applications correspond to executable graph edges.
def accounted (file : File) (ts : Tokens) (g : Graph) (a : Observation) :=
  let pos := a.callSite.2
  a.callSite.1 == 0 &&
    (!(file.headers.any fun h => h.brace < pos && pos < h.close) ||
     (evidence g).any (·.span.start == pos) ||
     (a.plans.isEmpty && a.symbol.isNone && ts.any fun t =>
       t.pos == pos && (t.text == word "int" || t.text == word "i32")))

def replay (src : Bytes) (r : Report) : Option Graph := do
  let (file,p,g) ← ThorCallParse.read src
  let ts ← ThorInput.scan src 0 [] []
  guard (elaborate p == some g)
  guard ((r.plain ++ r.wide ++ r.narrow).all (accounted file ts g))
  guard (!(evidence g).isEmpty && (evidence g).all (observed file ts r))
  return g

def accepts (src : Bytes) (r : Report) := (replay src r).isSome


theorem certificate {src r g} (ok : replay src r = some g) :
    ∃ file p ts, ThorCallParse.read src = some (file,p,g) ∧
      ThorInput.scan src 0 [] [] = some ts ∧ elaborate p = some g ∧ closed g ∧
      (∀ a ∈ r.plain ++ r.wide ++ r.narrow, accounted file ts g a) ∧
      (evidence g).isEmpty = false ∧
      ∀ s ∈ evidence g, ∃ n, expected file ts s = some n ∧
        (context r n.input).filter (fun a => a.callSite == n.row.callSite) = [n.row] ∧
        ∀ ref ∈ n.refs, r.links.filter (fun a => a.1 == ref.1) = [ref] := by
  simp [replay,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨file,p,graph,raw,ts,scan,compiled,extra,⟨nonempty,all⟩,rfl⟩ := ok
  refine ⟨file,p,ts,raw,scan,compiled,complete compiled,?_,by simpa using nonempty,?_⟩
  · intro a mem
    simp only [List.mem_append] at mem
    rcases mem with (h|h)|h
    · exact extra.1 a h
    · exact extra.2.1 a h
    · exact extra.2.2 a h
  intro s mem
  have checked := all s mem
  cases e : expected file ts s with
  | none => simp [observed,e] at checked
  | some n =>
    refine ⟨n,rfl,?_⟩
    simpa [observed,e,matchesNeed] using checked

theorem noWrongTarget {src r g s} (ok : replay src r = some g)
    (mem : s ∈ evidence g) (via : s.indirect = true) :
    s.owner.callback = some (s.selected.map Key.id) := by
  obtain ⟨_,_,_,_,_,formed,_⟩ := certificate ok
  exact ThorFrontInstances.indirect formed mem via


-- Check saved local arguments against native symbol offsets too. A nested
-- result uses its own call position and has no local identifier to look up.
open ThorFrontDispatch (bodyCalls complete)
open ThorFrontRead (slot)

def localRef (r : Report) (arg : ThorFrontInfer.Actual) : Bool :=
  match arg.ty with
  | .prior key =>
    if key == slot arg.site.2 then true else
    match r.links.filter (fun l => l.1 == arg.site.2) with
    | [(_,file,pos)] => file == arg.site.1 && pos < arg.site.2 && slot pos == key
    | _ => false
  | _ => true

def locals (src : Bytes) (r : Report) : Bool :=
  (ThorFrontRead.parse ("main",src) 0).any fun ds =>
    complete [] ds && decide (ThorFrontGraph.report ds [] = r.plain) &&
    ds.all fun d => (bodyCalls d.payload).all fun c => c.args.all (localRef r)

theorem earlier {r arg key} (hit : localRef r arg = true) (saved : arg.ty = .prior key)
    (localUse : key ≠ slot arg.site.2) :
    ∃ pos, pos < arg.site.2 ∧ slot pos = key ∧
      r.links.filter (fun l => l.1 == arg.site.2) = [(arg.site.2,arg.site.1,pos)] := by
  simp [localRef,saved,localUse] at hit
  split at hit
  · rename_i start file pos links
    simp at hit
    obtain ⟨⟨eq,lt⟩,same⟩ := hit
    have m : (start,file,pos) ∈ r.links.filter (fun l => l.1 == arg.site.2) := by simp [links]
    have e := (List.mem_filter.mp m).2
    simp at e
    exact ⟨pos,lt,same,by rw [links,e,eq]⟩
  · contradiction

theorem localCertificate {src r} (ok : locals src r = true) :
    ∃ ds, ThorFrontRead.parse ("main",src) 0 = some ds ∧ complete [] ds ∧
      ThorFrontGraph.report ds [] = r.plain ∧
      ∀ d ∈ ds, ∀ c ∈ bodyCalls d.payload, ∀ a ∈ c.args, localRef r a := by
  cases e : ThorFrontRead.parse ("main",src) 0 with
  | none => simp [locals,e] at ok
  | some ds =>
    simp [locals,e] at ok
    exact ⟨ds,rfl,ok.1.1,ok.1.2,ok.2⟩


-- Link the two independent observations of the same source. Reconstruct
-- cannot select a different graph on the strength of the emission hints.
theorem sameGraph {u : ThorCallInput.Input} {f p g out}
    (raw : ThorCallParse.read u.src = some (f,p,g))
    (built : ThorCallInput.reconstruct u = some out) : out.graph = g := by
  unfold ThorCallInput.reconstruct at built
  simp only [raw,bind,Option.bind_eq_some_iff] at built
  obtain ⟨_,first,_,_,_,_,_,_,_,_,last⟩ := built
  cases first
  split at last
  · cases last; rfl
  · contradiction

def paired (u : ThorCallInput.Input) (r : Report) (dst : Bytes) :=
  accepts u.src r && ThorCallInput.accepts u dst

theorem emitted {u r dst} (ok : paired u r dst = true) :
    ∃ out, ThorCallInput.reconstruct u = some out ∧ out.expected = dst ∧
      replay u.src r = some out.graph ∧ closed out.graph ∧
      ThorFrames.agrees out.graph (ThorFrames.compile out.graph) := by
  simp only [paired,accepts,Bool.and_eq_true,Option.isSome_iff_exists] at ok
  obtain ⟨⟨g,checked⟩,target⟩ := ok
  obtain ⟨out,built,text,valid,agree⟩ := ThorCallInput.checked target
  obtain ⟨_,_,_,raw,_⟩ := certificate checked
  exact ⟨out,built,text,by rw [sameGraph raw built,checked],valid,agree⟩

end ThorFrontSpecialize
