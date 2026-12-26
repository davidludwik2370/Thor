import P3FinalSource

/- Native declarations and primitive operations come from the selected
   tool and its SDK. The rules for using them are part of Thor. -/
namespace Production.Standard.Final.Binding.Odin
open PartC (Site Callee Value)
open General General.Source General.Spec General.Spec.Calculus Source.Sequence.Fold
open Scopes
set_option autoImplicit false

-- Only signature and source information, never a summary of the effect
-- of executing a Thor library procedure.
inductive Declaration where
  | retained (tree : Wiring.Form)
  | sorted (signature : Sorted.Installed)

abbrev Catalogue := Callee → Option Declaration

def retained (table : Catalogue) (k : Callee) : Option Wiring.Form := do
  let .retained tree ← table k | none
  let .atUse site _ _ _ := tree
  guard (site.atSource == k.1 && site.instances.contains k)
  return tree

-- Both the module and its visible declaration must match. Origin.classify
-- additionally checks the opening and the actual collection binding.
def identity (n : Origin.Native) (k : Callee) : Option (String × String) := do
  let .installed path pkg d := n | none
  guard (Reference.Surface.Opened.core.any fun m =>
    m.path == path && m.contents.identity == pkg && m.contents.active.contains d)
  guard (if d.candidates.isEmpty then k.1 == d.site else d.candidates.contains k)
  return (path,d.name)

def service (table : Catalogue) (n : Origin.Native) (k : Callee) : Option Service := do
  let _ ← retained table k
  match ← identity n k with
  | ("thor:basic","fmap") => some .map
  | ("thor:basic","pmap") => some .parallel
  | ("thor:basic","sorted") => some .sort
  | ("thor:basic","zip") => some .zip
  | ("thor:basic","sum") | ("thor:basic","and") | ("thor:basic","or") => some .reduce
  | ("thor:basic","scoped_arena") => some .arena
  | ("thor:basic","clone") | ("thor:basic","deepclone") | ("thor:basic","deepfree") => some .clone
  | ("thor:basic","hash") | ("thor:basic","try_hash") => some .digest
  | ("thor:format",_) => some .format
  | _ => none

-- The installed signature cannot replace a retained body. The source
-- rule Sorted.meaning still checks group placement, defaults and copying.
def sort (table : Catalogue) (n : Origin.Native) (k : Callee) : Option Sorted.Installed := do
  guard (identity n k == some ("thor:basic","sorted"))
  let .sorted i ← table k | none
  guard (i.decl.original.key == k)
  return i

-- Inherited machine and ABI operations. Values.Fixed takes the two
-- diagnostic strings from the source occurrence and the lexical binder.
structure NativeABI where
  atom : Written.LexicalAtom
  conversions : Signatures.Conversions
  machine : Machine
  layout : Incoming.Layout
  tags : TypeTokens
  scalars : Scalars
  containers : Containers
  text : Text
  tests : Tests
  strict : String → List Supply → Option Calculus.Primitive
  -- A comprehension's native storage depends on the input, requested
  -- columns and destination, never the loop body or filter results.
  buffer : Ground → Nat → List Ground → Ground → Bool → Option Builder
  field : Names.Using.Step → Ground → Option Ground
  project : Names.Using.Step → Value → Code
  location : Site → Value
  locationType : Ground
  split : List Ground → Value → List Value
  callback : Value → Option Callee
  sorter : Sorted.NativeSort Value

def abi (a : NativeABI) (t : Catalogue) : Values.ABI :=
  ⟨a.atom,a.conversions,a.machine,a.layout,a.tags,a.scalars,a.containers,a.text,
   a.tests,a.strict,a.buffer,a.field,a.project,a.location,a.locationType,a.split,
   a.callback,service t,sort t,a.sorter,retained t⟩

-- Allocator operations act on a single region or typed value. No native
-- operation gets to evaluate the function body or decide which results
-- to return, when to reload named cells, or when to close the region.
structure StorageOps where
  pointerBytes : Nat
  decode : Activation.Decode
  address : Slot → Ground → Value
  reserve : Slot → Ground → Code
  beginRegion : Code
  copyBacking : Value → Ground → Value → Code
  endRegion : Value → Code

def publishOne (m : StorageOps) (region : Value) (ty : Ground) (v : Value) : Code :=
  if v.references.isEmpty then Control.values [v]
  else .bind (m.copyBacking region ty v) fun
    | [w] =>
      if w.ty == v.ty && w.bits == v.bits && w.references.map Prod.fst == v.references.map Prod.fst
      then Control.values [w] else Choice.bad
    | _ => Choice.bad

-- Each output occurrence participates, even if two outputs name the
-- same allocation. Calculus.publication separately requires the entire
-- reference graph and independent ownership to survive region closure.
def publish (m : StorageOps) (types : List Ground) (region : Value) (vs : List Value) : Code :=
  if types.length == vs.length then
    Control.ordered ((types.zip vs).map fun (ty,v) => publishOne m region ty v)
  else Choice.bad

def memory (m : StorageOps) : Storage.Memory where
  pointerBytes := m.pointerBytes
  decode := m.decode
  address := m.address
  reserve := m.reserve
  scratch := m.beginRegion
  publish := publish m
  close token := Control.sequence (m.endRegion token) Control.skip

structure Native where
  values : NativeABI
  declarations : Catalogue
  storage : StorageOps
  entry : Entry.Interface

abbrev PlatformOps :=
  Provision.Kit → ThorInput.Bytes → Scope.Profile → (String × String) → Shapes → Native

def inherited (ops : PlatformOps) : Inherited := fun kit exe profile target shapes =>
  let p := ops kit exe profile target shapes
  ⟨abi p.values p.declarations,memory p.storage,p.entry⟩

end Production.Standard.Final.Binding.Odin
