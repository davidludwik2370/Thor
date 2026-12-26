import P3GeneralDeliveryProofs
import P3GeneralHostScalar

namespace Production.Standard.General.Resolved.Core
open PartC Control
set_option autoImplicit false

namespace Delivery

-- A selector evaluates at most one result arm. Certification nevertheless
-- depends on every retained arm, including alternatives after a match.
def armBuilt (t : Table) (pending : Keys) (arm : Option Expr × Expr) : Bool :=
  (arm.1.all fun test => (inspect t pending test).value.plain) &&
    (inspect t pending arm.2).value.constructed

theorem allArms (t : Table) (pending : Keys) (arms : List (Option Expr × Expr)) :
    (choices t pending arms).value.constructed = arms.all (armBuilt t pending) := by
  induction arms with
  | nil => simp [choices]
  | cons row rest ih =>
    rcases row with ⟨_|test,body⟩ <;>
      simp [choices,join,combine,Result.choice,sequential,armBuilt,ih]

theorem selectionBuilt (t : Table) (pending : Keys) (site : Site)
    (arms : List (Option Expr × Expr)) (miss : Expr) :
    (inspect t pending (.select site arms miss)).value.constructed ↔
      (∀ a ∈ arms, armBuilt t pending a) ∧ (inspect t pending miss).value.constructed := by
  simp [inspect,join,combine,Result.choice,allArms]

-- Branches have separate finalizers. A later common continuation may
-- not observe either retired header.
theorem bothRelease (keys : Keys) (test a b tail : Expr)
    (ok : settled keys (.thenDo (.conditional test a b) tail)) :
    settled keys a ∧ settled keys b ∧ untouched keys .retired tail := by
  simp [settled] at ok
  exact ⟨ok.1.1.2,ok.1.2,ok.2⟩

theorem noUseAfter (keys : Keys) (k other : Callee) (p : Site)
    (first : k ∈ keys) (second : other ∈ keys) :
    settled keys (.thenDo (.primitive p .release [.name k]) (.ret p [.name other])) = false := by
  have denied : untouched keys .retired (.ret p [.name other]) = false := by
    rw [untouched,List.all_eq_false]
    exact ⟨other,second,by simp [clearFor,allClear]⟩
  simp [settled,first,denied]

theorem innerFrame (keys : Keys) (p : Site) (slot : Callee) (body : Expr)
    (other : slot ∉ keys) :
    settled keys (.ensure body (.primitive p .retire [.name slot])) =
      settled keys body := by simp [settled,other]

theorem neverPays (k : Callee) (p : Site) (body : Expr) :
    settled [k] (.ensure body (.primitive p .retire [.name k])) = false := by
  simp [settled]

theorem aliasTransfer (source key : Callee) (t : Table) (pending : Keys)
    (body : Expr) (r : Report) (same : r.transfer = .single key) :
    (localReport [key] (.name source) body (inspect t pending (.name source)) r).transfer =
      .single source := by
  have eq : (Transfer.single key == .single key) = true := by
    change (key == key) = true
    exact beq_self_eq_true key
  simp [localReport,same,eq]

theorem freshIndependent (fields : Report) :
    (prim .buildText fields).value.constructed = fields.value.plain ∧
    (prim .buildText fields).value.scheduled = false ∧
    (prim .buildText fields).value.plain = false := by
  exact ⟨rfl,rfl,rfl⟩

end Delivery

-- An owned clone reads the live source and starts a separate allocation.
-- A compile-time result instead copies the actual bytes and consumes the
-- source ticket. A stale window fails the access check before either step.
theorem cloneSource (p : Site) (w : Window) :
    primitive p .cloneText [.data (.textOwner w)] =
      .action (.load p w 0 w.size "string" fun raw =>
        if Calls.chunk (.record raw) == some [] then values [.data (.record raw)]
        else Text.join p [.data (.record raw)]) := by rfl

theorem snapshotAccess (p : Site) (w : Window) :
    Early.snapshot p [.data (.textOwner w)] =
      .action (.load p w 0 w.size "string" fun raw =>
        if (Calls.chunk (.record raw)).isSome then
          .action (.release p w (values [.data (.record raw)]))
        else malformed "expected text bytes") := by rfl

theorem invalidSnapshot (p : Site) (w : Window) (ds : Files) (h : Heap) (n serial : Nat)
    (invalid : Flow.permitted h (.read w 0 w.size) = false) :
    Flow.finish (m := (Early.host ds).machine) n
      (config (Early.host ds) h (Early.snapshot p [.data (.textOwner w)]) [] serial) = none := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Flow.finish,snapshotAccess]
    simp [Flow.first,Project.machine,config,step,Flow.perform,Flow.passes,invalid,Calls.Mapping.embed]

-- For any store, the successful two-step handoff contains the exact
-- host bytes and has already retired their block. Neither a borrowed
-- window nor a stale header satisfies the premises of this reduction.
theorem snapshotBytes (p : Site) (w : Window) (ds : Files) (h : Heap) (n serial : Nat)
    (cell : Value) (j : Nat)
    (live : readable h w 0 w.size = some (cell,j))
    (plain : (bytesAt 8 cell j w.size "string").references = [])
    (auth : Flow.endable h w) :
    Flow.finish (m := (Early.host ds).machine) (n+3)
      (config (Early.host ds) h (Early.snapshot p [.data (.textOwner w)]) [] serial) =
        some ⟨[],.returned [bytesAt 8 cell j w.size "string"],(retire h w.base).shared⟩ := by
  have tag : (bytesAt 8 cell j w.size "string").ty = "string" := rfl
  rw [snapshotAccess]
  simp [Flow.finish,Flow.first,Project.machine,config,step,Flow.perform,Flow.passes,
    Flow.permitted,live,auth,Calls.Mapping.embed,Calls.chunk,Early.host,tag,guard,plain,values,resume,Early.encode,
    Calls.encode]

end Production.Standard.General.Resolved.Core
