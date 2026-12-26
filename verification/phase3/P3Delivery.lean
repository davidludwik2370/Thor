import P3Commands
import P3Diagnostic
import ThorJoinRetry

namespace Production.Delivery
open PartC
open ThorShipCall (Call call retry)
open ThorInput (Bytes)
set_option autoImplicit false

def fragments (pieces : List Piece) (file : String) :=
  pieces.filter (fun p => p.file == file)

def sources (ps : List Piece) : Tree :=
  (ps.map Piece.file).eraseDups.map fun name => (name,(fragments ps name).flatMap Piece.raw)

def originPairs (f : String) : Nat → List Piece → List (Site × Site)
  | _,[] => []
  | pos,p::ps =>
    ((f,pos,pos+p.raw.length),p.origin)::originPairs f (pos+p.raw.length) ps

-- A direct piece is a maximal exact source copy in emitted order.
-- Retained or generated text with a rewritten origin is never direct,
-- even if its length happens to be unchanged.
def segments : Nat → List Piece → List Diagnostic.Segment
  | _,[] => []
  | pos,p::ps =>
    let endPos := pos+p.raw.length
    ⟨pos,endPos,p.origin,decide (p.path = .direct)⟩::segments endPos ps

def maps (ps : List Piece) :=
  (ps.map Piece.file).eraseDups.flatMap fun f =>
    let xs := fragments ps f
    Diagnostic.graph f (xs.flatMap Piece.raw).length (segments 0 xs)

theorem lookupInMap {ps : List Piece} {file start stop site} :
    ((file,start,stop),site) ∈ maps ps ↔
      file ∈ (ps.map Piece.file).eraseDups ∧ start ≤ stop ∧
      stop ≤ ((fragments ps file).flatMap Piece.raw).length ∧
      Diagnostic.lookup ((fragments ps file).flatMap Piece.raw).length
        (segments 0 (fragments ps file)) start (stop-start) = some site := by
  constructor
  · intro member
    obtain ⟨name,has,hit⟩ := List.mem_flatMap.mp member
    have same : file = name := by
      obtain ⟨_,_,entry⟩ := List.mem_flatMap.mp hit
      obtain ⟨_,_,eq⟩ := List.mem_filterMap.mp entry
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp eq
      exact (congrArg (fun p : Site × Site => p.1.1) eq).symm
    subst name
    exact ⟨has,(Diagnostic.exactGraph ..).mp hit⟩
  · rintro ⟨has,ok⟩
    exact List.mem_flatMap.mpr ⟨file,has,(Diagnostic.exactGraph ..).mpr ok⟩

-- Generated files and adjacent resources have a common namespace.
-- Even equal payloads cannot justify two providers of the same name.
def assemble (lowered : Lowered) (resources : Tree) : Option Bundle :=
  let files := sources lowered.pieces ++ lowered.helpers
  if ((files ++ resources).map Prod.fst).Nodup then
    some ⟨files,lowered.arguments,resources,maps lowered.pieces,lowered.hostTrace⟩
  else none

theorem noCollision {l rs b} (ok : assemble l rs = some b) :
    ((b.files ++ b.resources).map Prod.fst).Nodup ∧
    b.files = sources l.pieces ++ l.helpers ∧ b.flags = l.arguments ∧
    b.origins = maps l.pieces ∧ b.hostTrace = l.hostTrace := by
  simp only [assemble] at ok
  split at ok
  · cases ok; exact ⟨by assumption,rfl,rfl,rfl,rfl⟩
  · contradiction

theorem fileBody {xs : Tree} (unique : (xs.map Prod.fst).Nodup)
    (k : String) (b : Bytes) (mem : (k,b) ∈ xs) :
    lookupHelper k xs = some b := by
  rw [uniqueHelper]
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with h|h
    · subst x
      have absent : xs.filter (fun x => x.1 == k) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        exact fun eq => unique.1 (List.mem_map.mpr ⟨y,hy,eq_of_beq eq⟩)
      simp [absent]
    · have different : x.1 ≠ k := fun eq => unique.1 (List.mem_map.mpr ⟨(k,b),h,eq.symm⟩)
      simp [beq_eq_false_iff_ne.mpr different,ih unique.2 h]

theorem helpers {l rs b} (ok : assemble l rs = some b)
    (file bytes) (mem : (file,bytes) ∈ l.helpers) :
    lookupHelper file (b.files ++ b.resources) = some bytes := by
  obtain ⟨unique,eq,_⟩ := noCollision ok
  exact fileBody unique _ _ (List.mem_append_left _ (eq.symm ▸ List.mem_append_right _ mem))

theorem locate (f : String) (lo : Nat) (ps : List Piece) (n : Nat) (whereAt : Site) (j : Nat)
    (h : originAt ps n = some (whereAt,j)) :
    ∃ a b, ((f,a,b),whereAt) ∈ originPairs f lo ps ∧ lo+n = a+j ∧ lo+n < b := by
  induction ps generalizing lo n with
  | nil => contradiction
  | cons p rest ih =>
    rw [originAt] at h
    by_cases fit : n < p.raw.length
    · rw [ite_eq_left fit] at h
      cases h
      exact ⟨_,_,List.mem_cons_self,rfl,by omega⟩
    · rw [ite_eq_right fit] at h
      obtain ⟨a,b,mem,offset,inside⟩ := ih (lo+p.raw.length) _ h
      exact ⟨a,b,List.mem_cons_of_mem _ mem,by omega,by omega⟩

-- Number every backend attempt, including an invocation after a mapped
-- edit. A successful trace has no unconsumed launch records.
abbrev Invocation := Call × Tree
def strict (c : Call) := c.2.1.any (fun x =>
  ["-vet","-vet-unused","-vet-unused-variables","-vet-unused-procedures"].contains x)
def fatal (c : Call) := c.2.1.contains "-warnings-as-errors"

inductive Reply where
  | accepted
  | collision
  | serial
  | edits (modified : Bundle)
  | rejected (diagnostics : List Notice)
  | failed (why : String)

abbrev Consumer := Nat → Call → Bundle → Reply

def finish (b : Bundle) (cmd : Option Call) (history : List Invocation) : Target :=
  ⟨b.files ++ b.resources,b.flags,cmd,history,b.hostTrace,b.origins⟩

-- compile_odin is nested inside run_backend. Each retry mutates the
-- command retained by the next enclosing iteration. A module retry
-- before a serial retry and the reverse have different argv.
def serialCall (c : Call) : Call :=
  (c.1,c.2.1 ++ ["-thread-count:1"],c.2.2)

def serialAllowed (c : Call) : Bool :=
  (c.2.1.head?.any fun v => v == "build" || v == "check") &&
    !c.2.1.any (·.startsWith "-thread-count:")

inductive Adjusted : Call → Call → Prop where
  | same (c) : Adjusted c c
  | modules {c last} : c.2.1.contains "-use-single-module" = false →
      Adjusted (retry c) last → Adjusted c last
  | serial {c last} : serialAllowed c → Adjusted (serialCall c) last → Adjusted c last

inductive Successful (native : Consumer) (raw : Bool) :
    Nat → Call → Bundle → List Invocation → Target → Prop
  | accepted {n c b history} (ok : native n c b = .accepted) :
      Successful native raw n c b history
        (finish b (some c) (history ++ [(c,b.files ++ b.resources)]))
  | modules {n c b history t}
      (ok : native n c b = .collision) (mapped : raw = false)
      (first : c.2.1.contains "-use-single-module" = false)
      (rest : Successful native raw (n+1) (retry c) b
         (history ++ [(c,b.files ++ b.resources)]) t) :
      Successful native raw n c b history t
  | serial {n c b history t}
      (ok : native n c b = .serial) (mapped : raw = false)
      (first : serialAllowed c)
      (rest : Successful native raw (n+1) (serialCall c) b
         (history ++ [(c,b.files ++ b.resources)]) t) :
      Successful native raw n c b history t
  | rewrite {n c b history modified t}
      (ok : native n c b = .edits modified) (mapped : raw = false)
      (permitted : strict c = false ∧ fatal c = false)
      (rest : Successful native raw (n+1) c modified
         (history ++ [(c,b.files ++ b.resources)]) t) :
      Successful native raw n c b history t

def Launched (native : Consumer) (r : ThorShipInput.Request) (opts : ThorShipCall.Options)
    (b : Bundle) (t : Target) : Prop :=
  match call r opts with
  | none => t = finish b none []
  | some c => Successful native opts.raw 0 c b [] t

theorem launchLog {native raw n c b history t} (ok : Successful native raw n c b history t) :
    ∃ last mid, t.command = some last ∧ t.launches = history ++ mid ++ [(last,t.files)] ∧
      Adjusted c last := by
  induction ok with
  | accepted => exact ⟨_,[],rfl,by simp [finish],.same _⟩
  | modules _ _ first _ ih =>
    obtain ⟨last,mid,cmd,all,choice⟩ := ih
    refine ⟨last,_::mid,cmd,by simpa [List.append_assoc] using all,?_⟩
    exact .modules first choice
  | serial _ _ first _ ih =>
    obtain ⟨last,mid,cmd,all,choice⟩ := ih
    exact ⟨last,_::mid,cmd,by simpa [List.append_assoc] using all,.serial first choice⟩
  | rewrite _ _ _ _ ih =>
    obtain ⟨last,mid,cmd,all,choice⟩ := ih
    exact ⟨last,_::mid,cmd,by simpa [List.append_assoc] using all,choice⟩

theorem generating {native r opts b t} (ok : Launched native r opts b t) :
    generationOnly t ↔ r.action = .transpile := by
  unfold Launched at ok
  cases h : call r opts with
  | none =>
    rw [h] at ok
    subst t
    exact ⟨fun _ => (ThorShipCall.noBackend ..).mp h,fun _ => ⟨rfl,rfl⟩⟩
  | some c =>
    rw [h] at ok
    obtain ⟨_,_,cmd,_⟩ := launchLog ok
    have absent : r.action ≠ .transpile := by
      intro bad
      have k := (ThorShipCall.noBackend r opts).mpr bad
      rw [k] at h; contradiction
    simp [generationOnly,cmd,absent]

end Production.Delivery
