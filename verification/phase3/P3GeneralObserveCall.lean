import P3GeneralPublishOrigin

namespace Production.Standard.General.History.SourcePlace.Calls
open PartC Control Lifetime Linking Agreement Agreement.Activation
set_option autoImplicit false

variable {p : Project Datum} {d : Profile} {x : Stack.SiteOf}
  {q t k : Flow.Config p.machine} {xs ys : List Row}

def view (p : Project Datum) (d : Profile) (x : Stack.SiteOf) :=
  Stack.scope (data p d x.id.serial) x

-- Use the ordinary activation relation. The only additional evidence
-- is the type judgment of the actual call, and the selected definition.
structure Measured (p : Project Datum) (ds : Modules Datum Ground) (d : Profile)
    (body : Procedure) (x : Stack.SiteOf) (q t k : Flow.Config p.machine)
    (xs ys : List Row) : Prop where
  table : p.table = Linking.table ds
  chosen : Linking.resolve ds x.declaration = some (define d body)
  ran : Activation.Run (view p d x) x.id q t k xs ys
  typed : Fits d (Stack.args (α := Datum) q.2.current)
    ((Stack.exiting (α := Datum) x.outer t.2).getD [])

variable {ds body}

theorem actual (r : Measured p ds d body x q t k xs ys) :
    d.head.key = x.declaration ∧
      ∃ params results locals fs first rest,
        q = config p q.1 (.call x.declaration x.id.call params) fs x.id.serial ∧
        Stack.depth fs = x.outer ∧
        Stack.exiting (α := Datum) x.outer t.2 = some results ∧
        Fits d params results ∧ d.head.enter params x.id.serial = some locals ∧
        xs = first :: rest ∧
        Until (paths p) (fun u => (view p d x).returned u = some x.id)
          (config p q.1 ((define d body).eval x.id.call locals x.id.serial)
            (.caller::fs) (x.id.serial+1)) rest t ∧
        observe (view p d x) x.id q t xs ys =
          ⟨q.1,t.1,xs,ys,result x.id (outcome d results),
            locals.filterMap argument,outgoing d results⟩ := by
  obtain ⟨callee,params,fs,first,rest,lookup,outer,call,front,tail⟩ := Stack.entered r.ran
  obtain ⟨results,returned,_,_,_⟩ := Stack.returned r.ran
  have args : Stack.args (α := Datum) q.2.current = params := by rw [call]; rfl
  have types := r.typed
  rw [args,returned] at types
  obtain ⟨locals,entered,prepared,_⟩ := framed types x.id.serial
  have target := (Linking.member r.chosen).2
  rw [r.table,Linking.table,r.chosen] at lookup
  cases lookup
  have evalEq : (define d body).activate x.id.call params x.id.serial =
      (define d body).eval x.id.call locals x.id.serial := by
    simp [Definition.activate,define,entered]
  rw [evalEq] at tail
  refine ⟨target,params,results,locals,fs,first,rest,call,outer,returned,types,
    entered,front,tail,?_⟩
  simp only [observe,view,Stack.scope,data,args,returned,prepared,Option.getD_some,Option.bind_some]

-- A contract is not allowed to select just those calls whose projection
-- succeeded. Both typed evidence and the contract must hold for every run.
def checks (p : Project Datum) (ds : Modules Datum Ground) (d : Profile)
    (body : Procedure) (s : Contracts.Summary) :=
  ∀ (x : Stack.SiteOf), x.declaration = d.head.key →
    ∀ q t k xs ys, Activation.Run (view p d x) x.id q t k xs ys →
      Measured p ds d body x q t k xs ys ∧ Holds s (observe (view p d x) x.id q t xs ys)

end Production.Standard.General.History.SourcePlace.Calls
