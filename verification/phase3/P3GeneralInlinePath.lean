import P3GeneralInlineAddress
import P3GeneralDialect

namespace Production.Standard.General.History.SourcePlace.Inline
open PartC Lifetime Control
set_option autoImplicit false

-- These are suffixes on an already resolved inline value, including
-- the referent after pointer auto-dereference. Stops at a header are
-- intentional. Dereferencing the backing needs its own saved address.
inductive Step where
  | field (key : Standard.Calls.Node)
  | index (key : Standard.Calls.Node)

-- The binding is already resolved. A field can share a spelling
-- with a predeclared name, such as len.
def identifier (n : Standard.Calls.Node) :=
  n.text != "_" && ThorFrontParse.isName ⟨ThorFrontResolve.spelling n.text,n.site.2.1⟩

def steps : Nodes → Option (List Step)
  | [] => some []
  | t::ts => do
    if t.text == "[" then
      guard (!t.body.isEmpty)
      return .index t :: (← steps ts)
    guard (t.text == ".")
    let k::ks := ts | none
    guard (identifier k)
    return .field k :: (← steps ks)

inductive Stop where
  | outside
  | trapped (site : Site)
  | undefined

-- A continuation runs with the effects of the index expression. The
-- original root is fixed before the first index, even if evaluation of
-- that index changes which pointer a variable holds. A trap or an exit
-- never evaluates the following suffix.
abbrev Reach (x y : Location) := ∃ path, descend x path = some y

theorem extendPath {x y z : Location} {a} (prefixOk : Reach x y)
    (hit : y.child a = some z) : Reach x z := by
  obtain ⟨xs,ok⟩ := prefixOk
  refine ⟨xs ++ [a],?_⟩
  rw [chain,ok]
  change (y.child a).bind (fun q => some q) = some z
  rw [hit]; rfl

variable {β : Type} (mode : Dialect.Source) (compat checked : Bool)
    (index : Standard.Calls.Node → (Int → β) → β) (stop : Stop → β)
    (root : Location) (done : (y : Location) → Reach root y → β)

def walk (x : Location) (prev : Reach root x) : List Step → β
  | [] => done x prev
  | s::more =>
    let go := fun a =>
      match hit : x.child a with
      | some y => walk y (extendPath prev hit) more
      | none => stop .outside
    match s with
    | .field k => go (.field k.text)
    | .index k =>
      match x.form with
      | .fixed n elem =>
        index k fun i =>
          let seq : Sequence := ⟨x.origin.allocation,n,elem.format.repr.width⟩
          match Dialect.select mode compat checked k.site seq .item [i] with
          | some (.selected _) => go (.item (mode.nativeBounds compat) i)
          | some (.trapped site) => stop (.trapped site)
          | some .undefined => stop .undefined
          | none => stop .outside
      | _ => stop .outside
termination_by structural rest => rest

def locate (env : Homes) (cells : List (Slot × Location)) (expr : Nodes)
    (use : (x y : Location) → Reach x y → β) : β :=
  match expr with
  | [] => stop .outside
  | name::tail =>
    match localAt env cells name.text,steps tail with
    | some x,some suffix =>
      if identifier name then
        walk mode compat checked index stop x (use x) x ⟨[],rfl⟩ suffix
      else stop .outside
    | _,_ => stop .outside

theorem liveAtRoot {x y : Location} (ok : Reach x y) (h : Heap) :
    y.origin.current h ↔ x.origin.current h := by
  obtain ⟨_,path⟩ := ok
  exact (follows path).2.2.2 h

-- No nesting of inline selections can upgrade a read-only location.
theorem pathWritable {x y : Location} {xs} (hit : descend x xs = some y) :
    y.origin.allocation.mutable → x.origin.allocation.mutable := by
  induction xs generalizing x with
  | nil => cases hit; exact id
  | cons a tail ih =>
    obtain ⟨z,one,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨d,_,next⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨v,sub,e⟩ := Option.bind_eq_some_iff.mp next
    cases e
    obtain ⟨_,_,_,_,_,_,_,restrict⟩ := inlineView sub
    exact fun allowed => restrict (ih rest allowed)

theorem permitsAddress {x y z : Location} {dst} (path : Reach x y)
    (ok : y.address dst = some z) :
    x.origin.allocation.mutable ∧ (∀ h, z.origin.current h ↔ x.origin.current h) ∧
    (∀ h, ¬z.origin.release h) := by
  obtain ⟨wr,_,_,_,_,_,_,_,_,stamp⟩ := captured ok
  refine ⟨?_,fun h => (stamp h).trans (liveAtRoot path h),fun h => borrowed h y ok⟩
  obtain ⟨_,selected⟩ := path
  exact pathWritable selected wr

end Production.Standard.General.History.SourcePlace.Inline

