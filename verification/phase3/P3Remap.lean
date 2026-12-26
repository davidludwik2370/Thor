import P3NativePatch

/- The baseline stores the graph of ALL in-file span queries rather than
   the Rust segment vector. Copying an interval clips an exact source run
   to the cut. A generated run keeps its whole origin, even when its byte
   length equals the length of that origin. Query the old graph with a
   clipped length to distinguish these cases without guessing exactness. -/
namespace Production.Delivery.Child.Remap
open PartC
open ThorInput (Bytes)
set_option autoImplicit false

inductive Place where
  | copy (first : Nat)
  | insert (site : Site)
  deriving DecidableEq

structure Piece where
  raw : Bytes
  place : Place
  deriving DecidableEq

def pieces (bs : Bytes) : Nat → List Patch → List Piece
  | n,[] => [⟨bs.drop n,.copy n⟩]
  | n,p::rest =>
    ⟨(bs.drop n).take (p.change.pos-n),.copy n⟩ ::
    ⟨p.change.bytes,.insert p.origin⟩ ::
    pieces bs (p.change.pos + p.change.drop) rest

theorem sameBytes {bs : Bytes} {ps : List Patch} {n : Nat} {out : Bytes}
    (made : rewrite bs n ps = some out) : (pieces bs n ps).flatMap Piece.raw = out := by
  induction ps generalizing n out with
  | nil => simp [rewrite] at made; simp [pieces,← made]
  | cons p ps ih =>
    simp only [rewrite,bind,Option.bind_eq_some_iff] at made
    obtain ⟨_,_,rest⟩ := made
    split at rest
    · obtain ⟨_,_,prog⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,ok,done⟩ := Option.bind_eq_some_iff.mp prog
      cases Option.some.inj done
      simp [pieces,ih ok]
    · obtain ⟨_,ok,done⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj done
      simp [pieces,ih ok]

abbrev Table := List (Site × Site)

def atPiece (table : Table) (file : String) (part : Piece) (i n : Nat) : Option Site :=
  match part.place with
  | .copy first => table.lookup (file,first+i,first+i+min n (part.raw.length-i))
  | .insert origin => some origin

-- Query the following piece at each internal boundary. The last
-- visible piece alone owns EOF, including an insertion at the very end.
def seek (table : Table) (file : String) (n : Nat) : List Piece → Nat → Option Site
  | [],_ => none
  | part::rest,i =>
    if i < part.raw.length || (rest.isEmpty && i == part.raw.length) then
      atPiece table file part i n
    else seek table file n rest (i-part.raw.length)

def get (table : Table) (file : String) (xs : List Piece) (i n : Nat) :=
  seek table file n (xs.filter (fun p => !p.raw.isEmpty)) i

def graph (table : Table) (file : String) (xs : List Piece) : Table :=
  let size := (xs.flatMap Piece.raw).length
  (List.range (size+1)).flatMap fun i =>
    (List.range (size+1-i)).filterMap fun n =>
      (get table file xs i n).map fun s => ((file,i,i+n),s)

def fileMap (table : Table) (name : String) (bs : Bytes) (edits : List Patch) : Table :=
  let localEdits := edits.filter (fun p => p.file == name)
  if localEdits.isEmpty then table.filter (fun e => e.1.1 == name)
  else graph table name (pieces bs 0 localEdits)

def rebuild (b : Bundle) (ps : List Patch) : Table :=
  b.files.flatMap (fun f => fileMap b.origins f.1 f.2 ps)

theorem exactGraph (table file xs lo hi source) :
    ((file,lo,hi),source) ∈ graph table file xs ↔ lo ≤ hi ∧
      hi ≤ (xs.flatMap Piece.raw).length ∧ get table file xs lo (hi-lo) = some source := by
  simp only [graph,List.mem_flatMap,List.mem_range,List.mem_filterMap,
    Option.map_eq_some_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨i,_,n,h,_,eq,⟨_,rfl,rfl⟩,rfl⟩
    exact ⟨by omega,by omega,by simpa using eq⟩
  · rintro ⟨order,valid,ok⟩
    exact ⟨lo,by omega,hi-lo,by omega,source,ok,⟨trivial,rfl,by omega⟩,rfl⟩

theorem untouched {ps : List Patch} {file : String} (table : Table) (bs : Bytes)
    (other : ∀ p ∈ ps, p.file ≠ file) :
    fileMap table file bs ps = table.filter (fun e => e.1.1 == file) := by
  have empty : ps.filter (fun p => p.file == file) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hit
    exact fun same => other p hit (eq_of_beq same)
  simp [fileMap,empty]

-- Intersecting a Rust segment with one verbatim chunk before rendering
-- a diagnostic is equivalent to restricting the original query length
-- to the remaining bytes of that chunk. This includes zero-width queries.
def cut (s : Diagnostic.Segment) (low high first : Nat) : Diagnostic.Segment :=
  let start := s.source.2.1 + (low-s.start)
  let origin := if s.exact then (s.source.1,start,start+(high-low)) else s.source
  ⟨first,first+(high-low),origin,s.exact⟩

theorem clip {s : Diagnostic.Segment} {low high i rest : Nat} (first n : Nat)
    (width : s.exact → s.source.2.2 = s.source.2.1 + (s.stop-s.start))
    (order : s.start ≤ low) (start : low ≤ i) (within : i < high)
    (last : high = min s.stop rest) :
    Diagnostic.translate (cut s low high first) (first+(i-low)) n =
      Diagnostic.translate s i (min n (rest-i)) := by
  cases h : s.exact with
  | false => simp [cut,Diagnostic.translate,h]
  | true =>
    have valid := width h
    simp [cut,Diagnostic.translate,h]
    constructor <;> omega

end Production.Delivery.Child.Remap
