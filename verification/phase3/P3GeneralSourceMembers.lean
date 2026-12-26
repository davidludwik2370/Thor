import P3GeneralSourceTypePatterns
import P3GeneralRecords

namespace Production.Standard.General.Source.Raw.Specialization
open PartC (Site)
open Sequence.Fold
set_option autoImplicit false

-- Concrete labels for the existing linking table. Graph closure checks
-- structural equality of the full specialization at every use as well.
-- No type identity is inferred by parsing a label back into a type.
def pack (xs : List String) :=
  String.join (xs.map fun x => toString x.length ++ ":" ++ x)

def source (p : Site) := pack [p.1,toString p.2.1,toString p.2.2]

def label : Ground → Option String
  | .native s => some ("n" ++ s)
  | .declared (k,[]) => some ("d" ++ source k)
  | .declared _ => none
  | .fixed n t => do return "a" ++ pack [toString n,← label t]
  | .slice t => do return "s" ++ (← label t)
  | .dynamic t => do return "v" ++ (← label t)
  | .pointer many t => do return (if many then "p" else "r") ++ (← label t)
  | .set t => do return "e" ++ (← label t)
  | .map k t => do return "m" ++ pack [← label k,← label t]
  | .aggregate kind fields => do
    let fs ← fields.mapM fun f => do return pack [f.1,← label f.2]
    return "g" ++ pack (kind::fs)
  | .callable pureFn conv args rs => do
    let ps ← args.mapM fun p => do
      guard p.supplied.isNone
      let perm := match p.permission with
        | .readOnly => "r" | .writable => "w" | .inferred => "i"
      return (if p.variadic then ".." else "") ++ perm ++ (← label p.type)
    return "f" ++ pack [toString pureFn,conv,pack ps,pack (← rs.mapM label)]
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals
    rename_i mem
    have h := List.sizeOf_lt_of_mem mem
    first
    | omega
    | have : sizeOf f.2 < sizeOf f := by cases f; simp; omega
      omega
    | have : sizeOf p.type < sizeOf p := by cases p; simp; omega
      omega

end Production.Standard.General.Source.Raw.Specialization

namespace Production.Standard.General.Source.Raw.Types
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold Resolved.Core
set_option autoImplicit false

abbrev Lookup := Site → Option Part
abbrev Members := List (String × Ground)

-- Layout is demanded only by value operations. A nominal name, even
-- through an alias, must agree with the selected declaration.
def nominalRow (lookup : Lookup) (ty : Ground) : Option (Callee × Row) := do
  let .declared k := ty | none
  let .record origin fields ← lookup k.1 | none
  guard (origin == k)
  return (k,← admitted fields)

-- A pointer word has the same layout for every pointee. Type identity
-- remains in Ground. In particular a field of type ^Node does not
-- demand the layout of Node while Node's layout is being derived.
def pointerWord : Calls.Shape := ⟨⟨"pointer",8,8,[]⟩,[]⟩

-- A result pack denotes an anonymous struct. Its layout and the keys
-- used to select a field depend on the ordered type, never the source
-- call or which overload supplied it. These private ordinal positions
-- identify fields within a layout. They are not source locations.
def plainRow (fs : Members) (reps : List (Calls.Ty × Bool)) : Option (Callee × Row) := do
  guard (fs.length == reps.length && !(reps.any Prod.snd))
  guard (fs.all fun f => !f.1.isEmpty && f.1 != "_")
  let key := "struct#" ++ (← Specialization.label (.aggregate "struct" fs))
  let cols := (fs.zip reps).mapIdx fun i ((name,ty),(repr,_)) =>
    Column.mk name (key,i,i+1) ty [] (some repr) false
  let layout ← Records.recordLayout key ((fs.zip reps).map fun pair => (pair.1.1,pair.2.1))
  return (((key,0,fs.length),[]),⟨cols,some layout⟩)

def storage (lookup : Lookup) : Ground → Option (Calls.Ty × Bool)
  | .native "int" => some (.int,false)
  | .native "bool" => some (.bool,false)
  | .pointer false _ => some (.record pointerWord,true)
  | .fixed n elem => do
    -- Inline arrays share the scalar byte representation used by
    -- Slot.image and Shape.decode. Pointer layouts need relocations.
    guard (0 < n)
    match elem with
    | .native .. | .fixed .. => pure ()
    | _ => none
    let (t,false) ← storage lookup elem | none
    let flags := if t.bools.isEmpty then [] else
      (List.range n).flatMap fun i => t.bools.map (i*t.width + ·)
    let layout := ("[" ++ toString n ++ "]" ++ t.name)
    return (.record ⟨⟨layout,n*t.width,t.alignment,[]⟩,flags⟩,false)
  | .aggregate "struct" fs => do
    let (_,row) ← plainRow fs (← fs.mapM fun f => storage lookup f.2)
    return (.record (← row.layout),false)
  | ty => do
    let (_,row) ← nominalRow lookup ty
    return (.record (← row.layout),row.columns.any Column.containsPointer)
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals
    rename_i mem
    have h := List.sizeOf_lt_of_mem mem
    have : sizeOf f.2 < sizeOf f := by cases f; simp; omega
    omega

def rowOf (lookup : Lookup) (ty : Ground) : Option (Callee × Row) := do
  if let .aggregate "struct" fs := ty then
    return ← plainRow fs (← fs.mapM fun f => storage lookup f.2)
  nominalRow lookup ty

def receiver : Ground → Ground × Bool
  | .pointer false elem => (elem,true)
  | t => (t,false)

def exposed (lookup : Lookup) (ty : Ground) : Option (List Names.Using.Member) := do
  let (base,indirect) := receiver ty
  let (k,r) ← rowOf lookup base
  return r.columns.map fun f => .field f.name ⟨k,.inl f.pos,indirect⟩ f.exposed

-- Coordinate and colour spellings designate the same in-place array
-- element. The enclosing field supplies the declaration identity.
def coordinates (n : Nat) : List (String × Nat) :=
  if n ≤ 4 then
    ([("x",0),("r",0),("y",1),("g",1),("z",2),("b",2),("w",3),("a",3)] :
      List (String × Nat)).filter (·.2 < n)
  else []

theorem coordinateBound {n i name} (ok : (name,i) ∈ coordinates n) : i < n ∧ n ≤ 4 := by
  unfold coordinates at ok
  split at ok
  · exact ⟨of_decide_eq_true (List.mem_filter.mp ok).2,by assumption⟩
  · contradiction

def embedded (lookup : Lookup) (anchor : Callee) (ty : Ground) :
    Option (List Names.Using.Member) := do
  let (base,indirect) := receiver ty
  if let .fixed n _ := base then
    guard (n ≤ 4)
    return (coordinates n).map fun (name,i) => .field name ⟨anchor,.inr i,indirect⟩ []
  exposed lookup ty

def representation (lookup : Lookup) (ty : Ground) := (storage lookup ty).map Prod.fst

def pointerBearing (lookup : Lookup) : Ground → Bool
  | .pointer .. => true
  | ty@(.declared _) => (storage lookup ty).any Prod.snd
  | _ => false

-- Blank fields occupy space without introducing their own name.
-- Keep their native storage identifiers private to layout lookup.
def Column.slot (f : Column) :=
  if f.name == "_" then Records.localName "_" f.pos else f.name

def fieldSite (p : Names.Using.Path) : Option Site := do
  let last ← p.getLast?
  return match last.member with
    | .inl pos => pos
    | .inr _ => last.owner.1

-- A direct redeclaration points at the new binder. Importing an
-- already-declared field points at the name already in the frame.
def conflict (fields : List Names.Using.Member) : Option Site := do
  let mut prior := []
  for (name,p) in Names.Using.paths [] fields do
    if let some prev := prior.lookup name then
      return ← fieldSite (if p.length == 1 then p else prev)
    prior := (name,p) :: prior
  none

def invalidEmbedding (ty : Ground) : Bool :=
  match (receiver ty).1 with
  | .native "int" | .native "bool" | .slice .. | .dynamic .. | .pointer .. => true
  | .fixed n _ => n > 4
  | _ => false

def recordFields (u : Frontend.Unit) (name : String) (key : Callee) (lookup : Lookup)
    (read : Tree → Option Part) (t : Tree) : Option (Except Site Row) := do
  guard ((header t).kind == "StructType" && (← group t "where").isEmpty)
  let fs ← child t "fields"
  let mut collected := #[]
  for f in children fs do
    guard ((header f).kind == "Field" && ((header f).wire.roles.lookup "default").isNone)
    let ty ← (← read (← child f "type")).ground
    let names ← group f "names"
    let first ← names.head?
    let anchor := site u first
    if (details f).promoted && invalidEmbedding ty then return .error anchor
    let inner ← if (details f).promoted then do
        guard (names.length == 1)
        embedded lookup (anchor,key.2) ty
      else some []
    let rep := storage lookup ty
    for n in names do
      guard ((header n).kind == "Ident")
      collected := collected.push (Column.mk (header n).name (site u n) ty inner
        (rep.map Prod.fst) (rep.any Prod.snd))
  let columns := collected.toList
  let fields := columns.map fun f => Names.Using.Member.field f.name ⟨key,.inl f.pos,false⟩ f.exposed
  if (Names.Using.insert [] (key,[]) fields).isNone then return .error (← conflict fields)
  let layout := do
    guard ((details t).attributes.isEmpty && ((header t).wire.roles.lookup "align").isNone)
    let items ← columns.mapM fun f => do return (f.slot,← f.carrier)
    Records.recordLayout (Records.localName name key.1) items
  return .ok ⟨columns,layout⟩

def members (lookup : Lookup) : Ground → Option Members
  | .aggregate "struct" fs => some fs
  | ty => do return (← rowOf lookup ty).2.columns.map fun f => (f.name,f.type)

def route (lookup : Lookup) (ty : Ground) (name : String) : Option Names.Using.Path := do
  (Names.Using.paths [] (← exposed lookup ty)).lookup name

def routeAt (lookup : Lookup) (source : Site) (ty : Ground) (name : String) :
    Option Names.Using.Path := do
  (Names.Using.paths [] (← embedded lookup (source,[]) ty)).lookup name

-- One selection step, shared by type queries, construction and
-- references. An offset exists only for a supported native layout.
def stepAt (lookup : Lookup) (ty : Ground) (step : Names.Using.Step) :
    Option (Column × Option Calls.Field) := do
  let (base,indirect) := receiver ty
  if let .fixed n elem := base then
    let .inr i := step.member | none
    guard (indirect == step.indirect && i < n && n ≤ 4)
    let carrier := representation lookup elem
    return (⟨toString i,step.owner.1,elem,[],carrier,pointerBearing lookup elem⟩,
      carrier.map fun t => Calls.Field.mk (toString i) (i*t.width) t)
  let (k,r) ← rowOf lookup base
  guard (k == step.owner && indirect == step.indirect)
  let .inl pos := step.member | none
  let f ← r.columns.find? (·.pos == pos)
  let native := do
    let (_,offset,repr) ← (← r.layout).layout.fields.find? (·.1 == f.slot)
    let carrier ← f.carrier
    guard (repr == carrier.name)
    return Calls.Field.mk f.slot offset carrier
  return (f,native)

def projectType (lookup : Lookup) (ty : Ground) (path : Names.Using.Path) : Option Ground :=
  path.foldlM (fun t s => do return (← stepAt lookup t s).1.type) ty

def memberType (lookup : Lookup) (ty : Ground) (name : String) : Option Ground := do
  if let .aggregate "struct" fs := ty then return ← fs.lookup name
  if let .fixed n elem := (receiver ty).1 then
    guard ((coordinates n).lookup name).isSome
    return elem
  projectType lookup ty (← route lookup ty name)

end Production.Standard.General.Source.Raw.Types
