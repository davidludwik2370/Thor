import P3GeneralSourceShareScope
import P3GeneralSourceFormatCases

namespace Production.Standard.General.Source.Raw.Tests.ShareCases
open PartC RequestTests Process Request Sharing Resolved.Core
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

def useShared := "import s \"thor:shared\""
def view (x : Input) (actual := "/src/runtime/shared") := do
  let base := Physical.effective x
  let w : ThorShipReads.World := fun
    | .binding "/src/runtime/shared" => some (.resolved actual)
    | q => base q
  let i ← ThorShipReads.run w (Origins.prepare host (Origins.request x))
  let j := Requests.key (Reviewed.canonical i)
  let c := Packages.context host j
  let img ← config host j
  let fs ← parse {img with disk := j.entries} j.entries
  let s ← Service.client w c fs [.shared]
  Sharing.program j s

def available : Support :=
  ⟨fun _ _ _ _ => some (.ok ()),fun _ _ _ => none,fun _ _ _ => none,fun _ _ _ => none⟩
def initial : Sharing.Store := {heap := ⟨Literal.initial,1⟩}

def execute (body : String) (cmd := "run") (uses := useShared) (io := available) := do
  let ⟨_,plan⟩ ← view (FormatCases.sample body uses cmd)
  (Sharing.run io Sharing.literal plan).run initial

def finished (body : String) (cmd := "run") (uses := useShared) := do
  let (.ok _,s) ← execute body cmd uses | none
  return s

def clean (s : Sharing.Store) := s.pools.all (·.2.cells.isEmpty) &&
  s.heap.shared.objects.isEmpty && s.heap.shared.owners.isEmpty

def observed (s : Sharing.Store) : Option Int := do
  let (_, .ordinary v) ← s.locals.head? | none
  if let .data (.flag b) := v then return b.toNat
  return (← Scalars.integralValue v).2

def value (body : String) (cmd := "run") (uses := useShared) := do
  let s ← finished body cmd uses
  guard (clean s)
  observed s

def invalid (body : String) := (view (FormatCases.sample body useShared)).isNone

def base := "h:=s.create(7);"
def simpleTest := base ++ "r:=s.try_read(h);x:=s.get(r);s.release(r);s.release(h)"
#guard (view (FormatCases.sample base useShared)).isSome
#guard (finished base).isSome
#guard value simpleTest == some 7

#guard value simpleTest "build" == some 7
#guard value (base ++ "w:=s.try_write(h);s.set(value=19,h=w);x:=s.get(w);s.release(w);s.release(h)") == some 19
#guard value "h:=s.create(false);w:=s.try_write(h);s.set(w,true);x:=s.get(w);s.release(w);s.release(h)" == some 1
#guard value "a:=create(8);r:=try_read(a);x:=get(r);release(a);release(r)" "run"
  "import _ \"thor:shared\" / create,try_read,get,release" == some 8
#guard (view (FormatCases.sample base useShared) "/other/shared").isNone
#guard (view (FormatCases.sample base "import s \"thor:graph\"")).isNone
#guard invalid "s:=8;h:=s.create(7)"
#guard invalid (base ++ "s.get(h)")
#guard invalid (base ++ "s.set(s.try_read(h),8)")
#guard invalid (base ++ "s.set(s.try_write(h),true)")
#guard invalid (base ++ "s.set(h=s.try_write(h),h=3)")
#guard invalid (base ++ "s.set(h=s.try_write(h),v=3)")
#guard invalid (base ++ "s.retain(s.downgrade(h))")
#guard invalid (base ++ "s.child(s.try_read(h))")
#guard invalid (base ++ "s.snapshot(s.try_read(h))")
#guard invalid (base ++ "a:>h;a=s.retain(h)")
#guard invalid (base ++ "a:=h;a=s.try_read(h)")
#guard invalid (base ++ "s.release(s.release(h))")

-- Loss of one ticket invalidates every copy. An independent ticket
-- stays live, and failed acquisitions are harmless to release.
#guard value (base ++ "a:>h;s.release(a);s.release(h);x:=s.valid(h)") == some 0
#guard value (base ++ "a:=s.retain(h);s.release(h);x:=s.valid(a);s.release(a)") == some 1
#guard value (base ++ "r:=s.try_read(h);q:=s.try_read(h);x:=s.valid(q);s.release(h);s.release(q);s.release(r)") == some 1
#guard value (base ++ "r:=s.try_read(h);w:=s.try_write(h);x:=s.valid(w);s.release(h);s.release(w);s.release(r)") == some 0
#guard value (base ++ "w:=s.try_write(h);r:=s.try_read(h);x:=s.valid(r);s.release(w);s.release(h)") == some 0
#guard value (base ++ "w:=s.try_write(h);x:=s.valid(s.try_write(h));s.release(h);s.release(w)") == some 0
#guard value (base ++ "w:=s.downgrade(h);s.release(h);x:=s.valid(w);s.release(w)") == some 1
#guard value (base ++ "w:=s.downgrade(h);r:=s.try_read(h);s.release(h);x:=s.valid(s.upgrade(w));s.release(w);s.release(r)") == some 0
#guard value (base ++ "w:=s.downgrade(h);a:=s.upgrade(w);s.release(h);x:=s.valid(a);s.release(a);s.release(w)") == some 1
#guard value (base ++ "w:=s.try_write(h);s.release(h);s.set(w,9);x:=s.get(w);s.release(w)") == some 9
#guard value (base ++ "s.release(h);a:=s.create(7);x:=s.valid(h);s.release(a)") == some 0

def parent := base ++ "a:=s.create_child(h);s.release(h);r:=s.try_read(a);s.release(a);"
#guard value (parent ++ "k:=s.child(r);s.release(r);q:=s.try_read(k);x:=s.get(q);s.release(q);s.release(k)") == some 7
#guard value (parent ++ "s.release(r);x:=s.valid(s.child(r))") == some 0
#guard value (base ++ "s.release(h);x:=s.valid(s.create_child(h))") == some 0

def later := base ++ "defer s.release(h);"
#guard value (later ++ "r:=s.try_read(h);defer s.release(r);x:=s.get(r)") == some 7
#guard value (later ++ "a:=h;h=s.retain(a);s.release(a);x:=s.valid(h)") == some 1
#guard value (later ++ "when false {s.release(h)};x:=s.valid(h)") == some 1
#guard (finished (later ++ "if s.valid(h) {h:=s.create(2);defer s.release(h);return};s.create(3)")).any clean
#guard value (later ++ "if s.valid(h) {r:=s.try_read(h);defer s.release(r)};w:=s.try_write(h);x:=s.valid(w);s.release(w)") == some 1
#guard value (later ++ "if false {s.release(h)} else {s.release(h)};x:=s.valid(h)") == some 0


def fault (body : String) (io := available) := do
  let (.error (p,msg),s) ← execute body "run" useShared io | none
  return (msg,p.2.2 - p.2.1,s.heap.shared.objects.length)

-- A stale alias fails at the attempted access. Trap and structured
-- return differ in whether the enclosing cleanup runs.
#guard fault (later ++ "r:=s.try_read(h);a:=r;s.release(r);x:=s.get(a)") ==
  some ("shared.get needs a live read or write guard","s.get(a)".length,1)
#guard fault (base ++ "w:=s.try_write(h);s.release(w);s.release(h);s.set(w,4)") ==
  some ("shared.set needs a live write guard","s.set(w,4)".length,0)
#guard (finished (later ++ "w:=s.try_write(h);defer s.release(w);defer s.set(w,3)")).any clean
#guard fault (later ++ "w:=s.try_write(h);defer s.set(w,3);defer s.release(w)") ==
  some ("shared.set needs a live write guard","s.set(w,3)".length,1)

def limitedRoom (_ : Site) (f : Family) (need : Need) (s : Sharing.Store) :
    Option (Except String Unit) :=
  if need == .ticket && decide (2 ≤ (s.pool f).count f.shape) then some (.error "ticket")
  else some (.ok ())

def limited : Support := {available with room := limitedRoom}

#guard fault (base ++ "a:=s.retain(h);b:=s.retain(a)") limited ==
  some ("ticket","s.retain(a)".length,1)
#guard (execute (later ++ "r:=s.try_read(h);w:=s.try_write(h);s.release(r);s.release(w)") "run"
  useShared limited).any (fun (a,s) => a.isOk && clean s)
#guard (execute (later ++ "i:=s.retain(h);s.release(i);b:=s.create(true);s.release(b)") "run"
  useShared limited).any (fun (a,s) => a.isOk && clean s)
#guard (execute (later ++ "a:=s.create_child(h);s.release(a)") "run"
  useShared limited).any (fun (a,s) => a.isOk && clean s)
#guard (execute (base ++ "a:=s.retain(h);s.release(h);s.release(a);b:=s.create(0)") "run"
  useShared limited).any (fun (a,s) => !a.isOk && clean s)
#guard (execute (later ++ "w:=s.try_write(h);defer s.release(w);s.set(w,2)") "run"
  useShared {available with room := fun _ _ _ _ => none}).isNone


def graphBody := "x:=7;h:=s.create_copy(&x);w:=s.try_write(h);k:=s.snapshot(w);s.replace_copy(w,k);s.free_snapshot(k);s.release(w);s.release(h)"
#guard !invalid graphBody
#guard invalid (graphBody.replace "try_write" "try_read")
#guard invalid (graphBody.replace "snapshot(w)" "copy_slice(w)")
#guard invalid (graphBody.replace "replace_copy(w,k)" "replace_copy(w,7)")


-- Instantiate the graph interface only for a single scalar pointee.
-- The source retains x, while the cell and each clone have independent
-- generations. The general graph layout remains a separate premise.
def intPtr : Ground := .pointer false (.native "int")
def leafSupport : Support := {available with
  clone := fun ty r h => do
    guard (ty == intPtr)
    let v ← h.shared.objects.lookup r
    guard (v.references.isEmpty && v.bits.length == 8)
    let (w,next) := claim h 9 9 v
    return (.ok w.base,next)
  release := fun ty r h => do
    guard (ty == intPtr && h.shared.owners.lookup r == some 9)
    return (.ok (),retire h r)}

-- This operand evaluator admits a single address of an ordinary
-- mutable int local. It obtains the value from the resolved slot.
def address {c : Body.Context} : Evaluate c := fun p ty x => do
  let [u] := x.uses | return ← missing
  if ty != intPtr then return ← Sharing.literal p ty x
  let .series ⟨_,.address (.native "int") _,_⟩ _ [.input k _] := u.operand | return ← missing
  let s ← get
  let some (.ordinary v) := s.locals.lookup k | return ← missing
  if s.heap.next != 1 then return ← missing
  let rep ← require (Body.reprOf (.native "int"))
  let image ← require (Scalars.image rep v)
  let (w,h) := claim s.heap 8 8 image
  set {s with heap := h}
  return Sharing.pointer w.base

def copies (io : Support) := do
  let ⟨_,plan⟩ ← view (FormatCases.sample graphBody useShared)
  (Sharing.run io address plan).run initial

def snapshot := (copies leafSupport).any fun (out,s) =>
  out.isOk && s.heap.next == 6 && s.pools.all (·.2.cells.isEmpty) &&
    s.heap.shared.owners == [(⟨8,1,0⟩,8)] &&
    s.heap.shared.objects.map Prod.fst == [⟨8,1,0⟩]

#guard snapshot

-- Failure before publication keeps the old root. Failure while
-- releasing the old copy leaves the replacement already installed.
def copyFails : Support := {leafSupport with
  clone := fun ty r h =>
    if h.next == 5 then some (.error "clone",h) else leafSupport.clone ty r h}
def freeFails : Support := {leafSupport with
  release := fun _ _ h => some (.error "release",h)}

def failed (io : Support) := do
  let (.error (_,msg),s) ← copies io | none
  let [(_,pool)] := s.pools | none
  let [(_,cell)] := pool.cells | none
  let ref ← Sharing.reference (← s.heap.shared.objects.lookup cell.data.base)
  return (msg,ref.generation,s.heap.next)

#guard failed copyFails == some ("clone",2,5)
#guard failed freeFails == some ("release",5,6)

def nilCase (op : Sharing.Operation) :=
  let arg := Datum.ordinary (.data (.record ⟨Types.pointerWord.layout.identity,List.replicate 8 0,[]⟩))
  (perform available ("x",1,2) ⟨⟨intPtr,0⟩,op⟩ [arg]).run initial

#guard (nilCase .freeSnapshot).any fun (x,s) => x.isOk && s.heap == initial.heap
#guard (nilCase .createCopy).any fun (x,_) => x.toOption.isNone


-- Named arguments change the delivery positions only. Reversing
-- these calls swaps which guard obtains access and where execution traps.
def firstRead := "s.set(value=s.get(s.try_read(h)),h=s.try_write(h))"
def firstWrite := "s.set(h=s.try_write(h),value=s.get(s.try_read(h)))"
#guard fault (base ++ firstRead) == some ("shared.set needs a live write guard",firstRead.length,1)
#guard fault (base ++ firstWrite) ==
  some ("shared.get needs a live read or write guard","s.get(s.try_read(h))".length,1)
#guard (finished (later ++ "a:=s.retain(h);defer s.release(a);return;s.create(0)")).any clean
#guard (finished (later ++ "a:=s.retain(h);defer s.release(a);s.create(0)")).any (fun s => !clean s)
#guard invalid (base ++ "if false {s.get(h)}")
#guard invalid (base ++ "if true {a:=h};s.release(a)")
#guard (view (FormatCases.sample "h:=create(7)" "import * \"thor:shared\"")).isNone
#guard (view (FormatCases.sample "s:=7;h:=s.create(7)" useShared)).isNone


end Production.Standard.General.Source.Raw.Tests.ShareCases
