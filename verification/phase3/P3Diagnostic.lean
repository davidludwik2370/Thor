import P3Meaning

/- Model of the location lookup in rust/src/emit.rs. Byte offsets and
   lengths are natural numbers. Machine saturation before clipping to a
   valid source extent makes no difference. A generated piece can have
   the same width as its origin and must still be treated as generated. -/
namespace Production.Diagnostic
open PartC
set_option autoImplicit false

structure Segment where
  start : Nat
  stop : Nat
  source : Site
  exact : Bool
  deriving DecidableEq

def translate (s : Segment) (offset length : Nat) : Site :=
  if s.exact then
    let p := s.source.2.1 + min (offset - s.start) (s.stop - s.start)
    (s.source.1, p, min s.source.2.2 (p + max length 1))
  else s.source

def fits (files : Tree) (s : Segment) :=
  inside files s.source ∧ s.start < s.stop ∧
  (s.exact → s.stop - s.start = s.source.2.2 - s.source.2.1)

theorem translated {files s} (good : fits files s) (offset length) :
    inside files (translate s offset length) := by
  obtain ⟨⟨raw,present,order,valid⟩,_,same⟩ := good
  unfold translate
  split
  next yes =>
    have span := same yes
    exact ⟨raw,present,by dsimp; omega,by dsimp; omega⟩
  next => exact ⟨raw,present,order,valid⟩

def lookup (size : Nat) (segments : List Segment) (offset length : Nat) : Option Site :=
  if offset > size then none else
    let split := (segments.takeWhile (fun s => s.start ≤ offset)).length
    segments[split-1]?.map fun s => translate s offset length

theorem safe {size segments offset length source files}
    (ok : ∀ s ∈ segments, fits files s)
    (mapped : lookup size segments offset length = some source) : inside files source := by
  unfold lookup at mapped
  split at mapped
  · contradiction
  · obtain ⟨_,atIndex,eq⟩ := Option.map_eq_some_iff.mp mapped
    exact eq ▸ translated (ok _ (List.mem_of_getElem? atIndex)) _ _

theorem containing {s : Segment} {before after : List Segment} {size i n : Nat}
    (left : ∀ t ∈ before, t.start ≤ i)
    (hit : s.start ≤ i) (within : i ≤ size)
    (right : ∀ t ∈ after, i < t.start) :
    lookup size (before ++ s::after) i n = some (translate s i n) := by
  have head : ((before ++ s::after).takeWhile (fun t => decide (t.start ≤ i))) = before ++ [s] := by
    induction before with
    | nil =>
      cases after with
      | nil => simp [hit]
      | cons t ts => simp [hit,Nat.not_le.mpr (right t List.mem_cons_self)]
    | cons h t ih =>
      have h1 := left h List.mem_cons_self
      have h2 := ih (fun a m => left a (List.mem_cons_of_mem _ m))
      simp [h1,h2]
  simp [lookup,within,head]

theorem generated {s : Segment} (flag : s.exact = false) (i n) :
    translate s i n = s.source := by simp [translate,flag]

theorem eof {s : Segment} (flag : s.exact = true) (width : s.stop - s.start =
    s.source.2.2 - s.source.2.1) (ok : s.source.2.1 ≤ s.source.2.2) (n) :
    translate s s.stop n = (s.source.1,s.source.2.2,s.source.2.2) := by
  simp [translate,flag,width,Nat.add_sub_of_le ok]

-- A pair of ranges alone is insufficient to distinguish the two policies.
example :
    let a : Segment := ⟨0,8,("x",3,11),true⟩
    translate a 4 1 = ("x",7,8) ∧
    translate {a with exact := false} 4 1 = ("x",3,11) := by decide

-- Normalize a range into its finite graph, including zero-length spans
-- at EOF. This is a mathematical projection, never a materialized file.
def graph (name : String) (size : Nat) (xs : List Segment) : List (Site × Site) :=
  (List.range (size+1)).flatMap fun lo =>
    (List.range (size+1-lo)).filterMap fun n =>
      (lookup size xs lo n).map fun source => ((name,lo,lo+n),source)

theorem exactGraph (name size xs lo hi source) :
    ((name,lo,hi),source) ∈ graph name size xs ↔
      lo ≤ hi ∧ hi ≤ size ∧ lookup size xs lo (hi-lo) = some source := by
  simp only [graph,List.mem_flatMap,List.mem_range,List.mem_filterMap,
    Option.map_eq_some_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨i,_,n,h,_,eq,⟨_,rfl,rfl⟩,rfl⟩
    exact ⟨by omega,by omega,by simpa using eq⟩
  · rintro ⟨order,valid,ok⟩
    exact ⟨lo,by omega,hi-lo,by omega,source,ok,⟨trivial,rfl,by omega⟩,rfl⟩

theorem marker {i n} (lo : 83 ≤ i) (hi : i < 128) :
    lookup 157 [⟨0,83,("quad.thor",0,83),true⟩,
      ⟨83,128,("quad.thor",83,84),false⟩,
      ⟨128,157,("quad.thor",84,113),true⟩] i n = some ("quad.thor",83,84) := by
  exact containing (before := [⟨0,83,("quad.thor",0,83),true⟩])
    (s := ⟨83,128,("quad.thor",83,84),false⟩)
    (after := [⟨128,157,("quad.thor",84,113),true⟩]) (n := n)
    (by simp) lo (by omega) (by simpa using hi)

end Production.Diagnostic
