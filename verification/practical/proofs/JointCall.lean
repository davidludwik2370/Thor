import OwnComposition
import GenCall
import FlowStack
import PickOrder

namespace Practical.Joint
open PartC Production Production.Standard.General Spec Application Control
set_option autoImplicit false

-- Split at the argument and return heaps. No premise asserts a run
-- of the indirect expression, any ordering of cleanup, or loan safety.
structure Call (α : Type) where
  project : Control.Project α
  modules : Linking.Modules α Ground
  defn : Linking.Definition α Ground
  key : Callee
  checked : Bool
  resolve : List α → Option Callee
  target : Term α
  atUse : Site
  args : List (Term α)
  ptr : List α
  saved : List α
  packs : List (List α)
  locals : List (Linking.Input α Ground)
  pos : Site
  result : List α
  start : Heap
  captured : Heap
  entry : Heap
  returned : Heap
  final : Heap
  n : Nat
  j : Nat
  l : Nat
  m : Nat
  last : Nat
  xs : List Effect
  ys : List Effect
  zs : List Effect
  ds : List (Exits.Registration α)
  tail : Exits.Trace
  path : Own.Path
  facts : Own.Slots Own.Facts
  owner : Own.Owner
  base : Lifetime.AccessPath
  loan : Lifetime.AccessPath
  decode : α → Option Lifetime.AccessPath
  offset : Nat
  width : Nat

variable {α : Type} (c : Call α)
structure Ready : Prop where
  capture : Runs c.project c.target c.start c.n c.xs (.normal c.ptr) c.captured c.j
  pass : Generic.Forward (β := Ground) c.ptr c.saved
  hit : c.resolve c.saved = some c.key
  arguments : Arguments c.project c.args c.captured c.j c.ys c.packs c.entry c.l
  graph : c.project.table = Linking.table c.modules
  found : Linking.resolve c.modules c.key = some c.defn
  entered : c.defn.header.enter c.packs.flatten c.l = some c.locals
  bound : Own.Source.Binding c.entry c.path c.owner c.base
  authorized : Own.Source.Authorizes c.facts c.path c.owner
  borrowed : Own.Source.Forward c.base c.loan
  fits : c.offset + c.width ≤ c.loan.allocation.size
  included : some c.loan ∈ c.packs.flatten.map c.decode
  body : c.loan.read c.entry c.offset c.width →
    Runs c.project (c.defn.eval c.atUse c.locals c.l) c.entry (c.l+1)
      c.zs (.ret c.pos c.result) c.returned c.m
  cleanup : Exits.Drain c.project (.normal c.result) c.ds.reverse
    c.returned c.m c.tail c.final c.last

def Rights := c.loan.read c.entry c.offset c.width ∧ ¬c.loan.release c.entry ∧
    ¬Vetting.legal c.entry (.transfer c.loan.allocation)

def Captured := c.locals.map Linking.Input.value = c.packs.flatten ∧
    some c.loan ∈ (c.locals.map Linking.Input.value).map c.decode

def Specialization := c.defn.header.key = c.key ∧
    ∀ row ∈ c.locals, row.storage = slot (row.formal.binder,c.key.2) false c.l

def Ranked := ∀ features score (xs ys : List Callable.Header),
    xs.Perm ys → Pick.winners features score xs = [c.defn.header] →
    (Pick.winners features score ys).map Linking.Head.key = [c.key]

theorem selection (r : Ranked c) (a : Selection.Input) (xs ys : List Callable.Header)
    (perm : xs.Perm ys) (winner : Selection.best a xs = [c.defn.header]) :
    (Selection.best a ys).map Linking.Head.key = [c.key] :=
  r (fun k => (a.group.native k).features) (Source.Sequence.Fold.Ranking.score a.group)
    xs ys perm winner

def Cleaned := c.tail.map Prod.fst = (c.ds.map Exits.Registration.key).reverse ∧
    Runs c.project (Exits.install c.ds (indirect c.checked c.resolve c.target c.atUse c.args))
      c.start c.n ((c.xs ++ (c.ys ++ c.zs)) ++ c.tail.flatMap Prod.snd)
      (.normal c.result) c.final c.last

theorem through_call (r : Ready c) :
    Rights c ∧ Captured c ∧ Specialization c ∧ Ranked c ∧ Cleaned c := by
  have loan := Own.Source.callback_read r.bound r.authorized r.borrowed r.fits
  obtain ⟨key,values,storage,run⟩ := Generic.dispatch (flag := c.checked) r.capture r.pass
    r.hit r.arguments r.graph r.found r.entered (r.body loan.1)
  refine ⟨loan,⟨values,values.symm ▸ r.included⟩,⟨key,storage⟩,?_,Exits.reverse_once run r.cleanup⟩
  intro features score xs ys perm pick
  have rev := (Pick.reorder features score perm).symm
  rw [pick] at rev
  rw [List.perm_singleton.mp rev,List.map_cons,key]
  rfl

end Practical.Joint
