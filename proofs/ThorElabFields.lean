import ThorElabLayout

/- The type table is processed in dependency order. Unsized by-value
   cycles have no earlier entry. A pointer does not demand its pointee.
   A record identity includes the entire specialized argument spine. -/
namespace ThorElabFields
open ThorElabLayout
open ThorFrontInfer (Ty Bindings substitute)
open ThorPlaceBounds (Area)
open ThorExpressions (Value Pack)
open ThorExpressionOps (Op pieces)
set_option maxHeartbeats 2200000

abbrev Table := List (Ty × Size)
abbrev Member := String × Ty

def registeredSize (table : Table) (t : Ty) :=
  ThorFrontWhere.normalize t >>= fun canon => table.lookup canon

def measure (abi : ABI) (table : Table) : Ty → Option Size
  | .nominal _ t => measure abi table t
  | .wrap k t => do
    if let some n := ThorLocalTyping.arrayLength k then
      return array n (← measure abi table t)
    primitive abi (.wrap k t) <|> registeredSize table (.wrap k t)
  | t => primitive abi t <|> registeredSize table t

def member (abi : ABI) (table : Table) (resolve : Ty → Option Ty) (item : Member) : Option Field := do
  let t ← ThorFrontWhere.normalize (← resolve item.2)
  return ⟨item.1,t,← measure abi table t⟩

structure Struct where
  format : Format
  fields : List Field
  deriving DecidableEq, Repr

def make (resolve : Ty → Option Ty) (abi : ABI) (table : Table) (m : Format) (xs : List Member) :
    Option Struct := do
  guard ((xs.map Prod.fst).filter (· != "_")).Nodup
  return ⟨m,← xs.mapM (member abi table resolve)⟩

def build (native : Bool) (bs : Bindings) (abi table m xs) :=
  make (if native then ThorElabTypes.instantiate bs else substitute bs) abi table m xs

theorem structSame (bs abi table m xs) :
    build true bs abi table m xs = build false bs abi table m xs := by
  simp [build,funext (ThorElabTypes.substitution bs)]

def schema (s : Struct) := positions s.format {} s.fields
def bytes (s : Struct) := size s.format s.fields
def compile (s : Struct) := push s.format {} [] s.fields

theorem derived (s : Struct) : compile s = (bytes s,schema s) := layout ..

def register (native : Bool) (table : Table) (key : Ty) (s : Struct) : Option Table := do
  guard (table.lookup key).isNone
  return (key,if native then (compile s).1 else bytes s)::table

theorem tableSame (table key s) : register true table key s = register false table key s := by
  simp [register,derived]

theorem known {table key s out} (ok : register false table key s = some out) :
    out.lookup key = some (bytes s) ∧ table.lookup key = none := by
  cases h : table.lookup key <;> simp [register,h,guard,Alternative.failure] at ok
  subst out
  simp

structure Decl where
  key : Ty
  bindings : Bindings
  format : Format
  members : List Member

def assemble (native : Bool) (abi : ABI) : Table → List Decl → Option Table
  | t,[] => some t
  | t,d::ds => do
    let s ← build native d.bindings abi t d.format d.members
    let id ← if native then ThorElabTypes.canonical d.bindings d.key
             else ThorFrontWhere.identityOf d.bindings d.key
    let u ← register native t id s
    assemble native abi u ds

theorem nested (abi t ds) : assemble true abi t ds = assemble false abi t ds := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih => simp only [assemble,structSame,tableSame,ThorElabTypes.identityOf,ih,↓reduceIte,Bool.false_eq_true]

-- Fields may contain blanks, but a selector cannot name a blank.
def lookup (ps : List Position) (name : String) :=
  if name == "_" then none else ps.find? (fun p => p.field.name == name)

def select (native : Bool) (s : Struct) (owner : Ty) (name : String) :
    Option ThorPlaceOps.Op := do
  let p ← lookup (if native then (compile s).2 else schema s) name
  return .select owner p.field.ty p.cell p.field.size.cells

theorem selector (s t name) : select true s t name = select false s t name := by
  simp [select,derived]

theorem inside {s name p} (h : lookup (schema s) name = some p) :
    p.byte+p.field.size.bytes ≤ (bytes s).bytes ∧
    p.cell+p.field.size.cells ≤ (bytes s).cells := by
  unfold lookup at h
  split at h
  · contradiction
  · have a := bounded s.format {} s.fields p (List.mem_of_find?_eq_some h)
    exact ⟨Nat.le_trans a.1 (fits ..),a.2⟩

theorem project {s name p} (h : lookup (schema s) name = some p) (a : Area)
    (width : a.count = (bytes s).cells) :
    ThorPlaceBounds.field a p.cell p.field.size.cells =
      some {a with first := a.first+p.cell,count := p.field.size.cells} := by
  simp [ThorPlaceBounds.field,width,(inside h).2]

def sequence (abi : ABI) (table : Table) (base t : Ty) : Option ThorPlaceOps.Sequence := do
  let desc ← measure abi table t
  return ⟨base,t,desc.cells⟩

theorem stride {abi table t z} (ok : measure abi table t = some z) (n k)
    (count : ThorLocalTyping.arrayLength k = some n) :
    measure abi table (.wrap k t) = some (array n z) ∧
    sequence abi table (.wrap k t) t = some ⟨.wrap k t,t,z.cells⟩ := by
  simp [measure,count,sequence,ok]

def unpack (native : Bool) (s : Struct) (owner : Ty) : Option Op := do
  guard (!s.format.overlap)
  let fs := if native then (compile s).2.map Position.field else s.fields
  return .unpack owner (fs.map Field.ty) (fs.map (·.size.cells))

theorem expansion (s owner) : unpack true s owner = unpack false s owner := by
  simp [unpack,derived,schema,declared]

theorem exactSplit (xs : List (List Int)) :
    pieces (xs.map List.length) xs.flatten = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pieces,ih]

theorem splitFields {fs : List Field} {xs : List (List Int)}
    (shapes : xs.map List.length = fs.map (·.size.cells)) :
    pieces (fs.map (·.size.cells)) xs.flatten = some xs := by
  rw [← shapes,exactSplit]

-- An operator works on the data fields only. Native double-star
-- expansion above still includes every explicit blank field.
abbrev Combine := Int → Int → Int
def operators (rule : Ty → Combine) (fs : List Field) : ThorValues.Layout :=
  fs.map (fun f => if f.name == "_" then none else some (rule f.ty))

def arithmetic (native : Bool) (s : Struct) (rule : Ty → Combine) :=
  if native then (ThorValues.packed (operators rule ((compile s).2.map Position.field))).map some
  else operators rule s.fields

theorem operations (s rule x y) :
    ThorValues.record (arithmetic true s rule) x y =
      ThorValues.record (arithmetic false s rule) x y := by
  simp [arithmetic,derived,schema,declared,ThorValues.padding]

-- The value sizes checked by aggregate expansion also yield the
-- argument and result offsets consumed by the procedure model.
theorem frame (g i) (xs : Pack) :
    (ThorInvokeFrame.offsets g i xs).map Area.count = xs.map (·.cells.length) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [ThorInvokeFrame.offsets,ih]

end ThorElabFields
