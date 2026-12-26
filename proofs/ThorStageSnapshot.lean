import ThorStageDemand

/- A resolved descriptor is per value, after choosing the active union
   variant and expanding the actual elements. No helper address belongs
   to a frozen value. Even nested views read only their selected cells. -/
namespace ThorStageSnapshot
open ThorExpressions (Value)
open ThorStageDemand (Family)
open ThorPlaceMemory (Cells)
open ThorCompositionPilot (World)
open ThorFrontInfer (Ty)
set_option maxHeartbeats 2400000

inductive Kind where
  | text | slice | dynamic | number
  deriving DecidableEq, Repr

structure Meta where
  kind : Kind
  len : Nat
  stride : Nat
  capacity : Nat
  nil : Bool := false
  deriving DecidableEq, Repr

def Meta.ok (m : Meta) :=
  (if m.kind == .dynamic then decide (m.len ≤ m.capacity) else m.len == m.capacity) &&
  (!m.nil || m.capacity * m.stride == 0) &&
  (m.kind != .text || m.stride == 1)

def Meta.extra (m : Meta) : Cells := if m.kind == .dynamic then [m.capacity] else []
def Meta.header (m : Meta) (r b : Int) (w : Bool) : Cells :=
  [r,b,m.len,m.stride,if w then 1 else 0] ++ m.extra

theorem descriptor (t : Ty) (m : Meta) (r b : Nat) (w) :
    m.header r b w =
      (ThorPlaceBounds.encode t ⟨r,b,m.len,m.stride,w⟩).cells ++ m.extra := rfl

inductive Shape where
  | raw (width : Nat)
  | pair (fst snd : Shape)
  | ref (info : Meta) (content : Shape)
  deriving DecidableEq, Repr

def width : Shape → Nat
  | .raw n => n
  | .pair a b => width a + width b
  | .ref m _ => 5 + m.extra.length

def size : Shape → Nat
  | .raw n => n
  | .pair a b => size a + size b
  | .ref _ t => size t

def count : Shape → Nat
  | .raw _ => 0
  | .pair a b => count a + count b
  | .ref m t => if m.nil then 0 else 1 + count t

def well : Shape → Bool
  | .raw _ => true
  | .pair a b => well a && well b
  | .ref m t => m.ok && width t == m.len*m.stride && well t &&
    (!m.nil || t == .raw 0) &&
    (m.kind != .text && m.kind != .number || t == .raw (width t))

-- Text can be static. Owned sequences always require a runtime binding,
-- even when empty. A logical number may itself be a constant but a
-- record containing one is reconstructed at runtime.
def combine : Family → Family → Family
  | .opaque,_ | _,.opaque => .opaque
  | .number,_ | _,.number | .aggregateNumber,_ | _,.aggregateNumber => .aggregateNumber
  | .owned,_ | _,.owned => .owned
  | .text,_ | _,.text => .text
  | _,_ => .plain

def family : Shape → Family
  | .raw _ => .plain
  | .pair a b => combine (family a) (family b)
  | .ref m t => match m.kind with
    | .text => .text
    | .number => .number
    | _ => combine .owned (family t)

def static (t : Shape) := match family t with
  | .plain | .text | .number => true
  | _ => false

structure Frozen where
  ty : Ty
  shape : Shape
  data : Cells
  deriving DecidableEq, Repr

def Frozen.valid (v : Frozen) := well v.shape && v.data.length == size v.shape

abbrev Heap := Nat → Option Cells
def memory (w : World) : Heap := fun i =>
  if w.state.memory.heap.alive i then some (ThorPlaceMemory.cells w i) else none

def view (h : Heap) (m : Meta) (xs : Cells) : Option Cells := do
  let r::b::_ := xs | none
  guard (xs == m.header r b true || xs == m.header r b false)
  if m.nil then
    guard (r == -1 && b == 0)
    return []
  guard (0 ≤ r && 0 ≤ b)
  let data ← h r.toNat
  let n := m.len * m.stride
  guard (b.toNat + n ≤ data.length)
  return (data.drop b.toNat).take n

theorem slice {w : World} {r b : Nat} {m : Meta} (live : w.state.memory.heap.alive r)
    (bound : b + m.len*m.stride ≤ (ThorPlaceMemory.cells w r).length)
    (hn : m.nil = false) (rw) :
    view (memory w) m (m.header r b rw) =
      some (ThorPlaceMemory.load w ⟨r,b,m.len*m.stride,rw⟩) := by
  cases rw <;> simp [view,Meta.header,guard,hn,memory,live,bound,ThorPlaceMemory.load]

-- Specification, by structural projection.
def capture (h : Heap) : Shape → Cells → Option Cells
  | .raw n, xs => if xs.length = n then some xs else none
  | .pair a b, xs => do
    let l ← capture h a (xs.take (width a))
    let r ← capture h b (xs.drop (width a))
    return l ++ r
  | .ref m t, xs => do
    let ys ← view h m xs
    capture h t ys

-- The helper traverses in order with an accumulator. It cannot
-- publish a prefix, even when the final nested header is unreadable.
def write (h : Heap) : Shape → Cells → Cells → Option Cells
  | .raw n,xs,buf => if xs.length == n then some (buf ++ xs) else none
  | .pair a b,xs,buf => do
    let next ← write h a (xs.take (width a)) buf
    write h b (xs.drop (width a)) next
  | .ref m t,xs,buf => do
    let data ← view h m xs
    write h t data buf

theorem serialized (h t xs buf) :
    write h t xs buf = (capture h t xs).map (buf ++ ·) := by
  induction t generalizing xs buf with
  | raw n => simp [write,capture]
  | pair a b ha hb =>
    simp only [write,ha,hb,capture]
    cases capture h a (xs.take (width a)) <;> cases capture h b (xs.drop (width a)) <;>
      simp [List.append_assoc]
  | ref m t ih => cases v : view h m xs <;> simp [write,capture,v,ih]

theorem length {h t xs ys} (hit : capture h t xs = some ys) :
    ys.length = size t := by
  induction t generalizing xs ys with
  | raw n => simp [capture] at hit; grind [size]
  | pair a b ha hb =>
    simp only [capture,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,p,_,q,rfl⟩ := hit
    simp [size,ha p,hb q]
  | ref m t ih =>
    simp only [capture,bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,p⟩ := hit
    exact ih p

def freeze (native : Bool) (w : World) (t : Shape) (v : Value) : Option Frozen := do
  guard (well t)
  let data ← if native then write (memory w) t v.cells [] else capture (memory w) t v.cells
  return ⟨v.ty,t,data⟩

theorem frozen (w t v) : freeze true w t v = freeze false w t v := by
  simp [freeze,serialized]

theorem valid {w t v f} (hit : freeze false w t v = some f) :
    f.valid ∧ f.ty = v.ty ∧ f.shape = t := by
  cases ok : well t <;> cases h : capture (memory w) t v.cells <;>
    simp [freeze,guard,ok,h,failure] at hit
  subst f
  simp [Frozen.valid,ok,length h]

end ThorStageSnapshot
