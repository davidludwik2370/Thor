import P3GeneralSourceQueryReading
import P3GeneralSourceQueryFaults

/- A result query consumes the ordinary application judgment exactly
   once. It does not resolve a second signature or run an operand. -/
namespace Production.Standard.General.Source.Raw.QueryFault
open Sequence.Fold Raw.Types
open ThorFrontParse (Tree)
set_option autoImplicit false

-- Treat errors and missing input differently, including when the
-- missing input is on a branch which is never executed at runtime.
theorem badSyntax {t} (p check) (bad : queryCall t = none) :
    decideQuery p t check = some (.error (query p)) := by
  simp only [decideQuery,bad]

theorem unresolved {t call check} (p) (shape : queryCall t = some call)
    (missing : check call = none) : decideQuery p t check = none := by
  simp only [decideQuery,shape,missing]

theorem propagated {t call check e} (p) (shape : queryCall t = some call)
    (bad : check call = some (.error e)) : decideQuery p t check = some (.error e) := by
  simp only [decideQuery,shape,bad]

theorem invalidResults {t call check rs cb} (p) (shape : queryCall t = some call)
    (read : check call = some (.ok (.applied rs cb)))
    (bad : rs = [] ∨ ¬ ((Application.fields rs).map Prod.fst).Nodup) :
    decideQuery p t check = some (.error (query p)) := by
  rcases bad with rfl|h
  · simp [decideQuery,shape,read,project]
  · simp [decideQuery,shape,read,project,h]

theorem projection {p x v} :
    project p x = some (.ok v) ↔ Types.inspect [x] = some v := by
  cases x <;> try solve | simp [project,Types.inspect]
  rename_i rs cb
  cases rs with
  | nil => simp [project,Types.inspect,Application.query,guard]
  | cons a rest =>
    by_cases h : ((Application.fields (a::rest)).map Prod.fst).Nodup
    · simp only [project,h,decide_true,List.isEmpty_cons,Bool.not_true,Bool.or_self,
        Bool.false_eq_true,ite_false]
      cases Types.inspect [.applied (a::rest) cb] <;> simp
    · simp [project,Types.inspect,h,guard,Option.bind_eq_some_iff]

-- Success agrees in both directions, with the exact ordered results
-- and the declared callback interface, for any source of a checked call.
theorem accepted {t} (p check v u) (kind : (header t).kind = "Call") :
    decideQuery p t check = some (.ok v) ↔
      ∃ call x, queryCall t = some call ∧ check call = some (.ok x) ∧
        applyAt u t .query [x] = some v := by
  cases shape : queryCall t with
  | none => simp [shape,decideQuery]
  | some call =>
    simp only [decideQuery,shape,Option.some.injEq,exists_and_left]
    cases r : check call with
    | none => simp [r]
    | some res =>
      cases res with
      | error => simp [r]
      | ok x => simp [projection,applyAt,kind,shape,guard,r]

-- Both directions use the original source reader. A missing provider
-- cannot be filled by a signature which merely has the expected shape.
theorem completed (lookup) {read t call rs cb} (u v) (shape : queryCall t = some call)
    (hit : read call = some (.applied rs cb)) (kind : (header t).kind = "Call") :
    atSource lookup u read t = some (.ok v) ↔
      applyAt u t .query [.applied rs cb] = some v := by
  rw [atSource,accepted _ _ _ u kind]
  simp [shape,operand,hit]

theorem refused (lookup) {read t call e} (u) (shape : queryCall t = some call)
    (failed : read call = none) (why : argument lookup (site u t) u read call = some e) :
    atSource lookup u read t = some (.error e) := by
  apply propagated _ shape
  simp [operand,failed,why]

theorem incomplete (lookup) {read t call} (u) (shape : queryCall t = some call)
    (failed : read call = none) (unknown : argument lookup (site u t) u read call = none) :
    atSource lookup u read t = none := by
  apply unresolved _ shape
  simp [operand,failed,unknown]

-- No fallback from a failed query to an ordinary procedure. The
-- synthetic set constructor and directive nodes are distinct syntax.
theorem formed {s a u values outer t xs native} {args : List Part}
    (kind : (header t).kind = "Call") (plain : Operand.marker t = none)
    (ordinary : setElement t xs = none) (callee : role t xs "callee" = some Part.query)
    (placed : named t xs "args" = some args) :
    formationStep s a u values outer t xs native = (applyAt u t .query args,[]) := by
  have noRoute : witnessed s a u t xs = none := by
    unfold witnessed formCall
    cases f : child t "callee" <;> simp [kind,guard,callee,placed,Part.selected]
  simp [formationStep,plain,noRoute,kind,callee,Part.selected,readPart,ordinary,placed,Part.ground]

-- Compose the checked child with the actual type fold at its parent.
-- Its uses belong to the child, so the parent neither replaces them
-- with a new target nor duplicates them. No equality of output types
-- or independent target choice is required from the caller.
theorem fromCall (lookup) {s a u values outer t xs native call inner part notes read}
    (kind : (header t).kind = "Call") (plain : Operand.marker t = none)
    (ordinary : setElement t xs = none) (callee : role t xs "callee" = some Part.query)
    (shape : queryCall t = some call)
    (check : witnessed s a u call inner = some (part,notes))
    (child : read call = some part) (placed : named t xs "args" = some [part]) :
    ∀ v, atSource lookup u read t = some (.ok v) ↔
      formationStep s a u values outer t xs native = (some v,[]) ∧
      ∃ m ∈ notes, ∃ ty, Application.query m.provider.outputs = some ty ∧
        v.ground = some ty := by
  intro v
  rw [formed kind plain ordinary callee placed]
  obtain ⟨m,tail,cb,_,eq,_⟩ := selectedProvider check
  rw [eq] at child
  rw [completed lookup u v shape child kind,← eq]
  constructor
  · intro ok
    obtain ⟨provider,has,ty,_,answer,result⟩ := providerAnswer check ok
    exact ⟨by rw [ok],provider,has,ty,answer,result⟩
  · exact fun h => (Prod.mk.inj h.1).1

-- Rejection cannot be manufactured from an absent result or from
-- inconsistent evidence about the nested procedure type.
theorem absentMetadata {t call check rs cb} (p) (shape : queryCall t = some call)
    (hit : check call = some (.ok (.applied rs cb))) (ne : rs ≠ [])
    (distinct : ((Application.fields rs).map Prod.fst).Nodup)
    (missing : Types.inspect [.applied rs cb] = none) : decideQuery p t check = none := by
  simp [decideQuery,shape,hit,project,distinct,ne,missing]

-- The source-level expression fallback needs a real plan. Even in
-- that case the decision can only observe the checked call's outputs.
theorem placedAnswer {c env t xs answer use}
    (hit : Body.examine c env t xs = some (answer,use)) :
    use.typeOnly ∧ use.sinks = [] ∧
    ∃ call edge, queryCall t = some call ∧ Body.expression c env call = some use.operand ∧
      use.operand.callView = some edge ∧
      project (site c.unit t) (.applied edge.head.outputs
        (Operand.callbackView c.src c.answers (Body.readType c env) call use.operand)) =
        some (.ok answer) := by
  unfold Body.examine at hit
  simp only [Bind.bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,f,_,rest⟩ := hit
  cases f <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at rest
  obtain ⟨call,shape,x,read,edge,selected,_,_,plan,_,a,check,rfl,rfl⟩ := rest
  exact ⟨rfl,rfl,call,edge,shape,read,selected,projection.mpr check⟩

end Production.Standard.General.Source.Raw.QueryFault

namespace Production.Standard.General.Source.Raw.Types
open Sequence.Fold
set_option autoImplicit false

-- The only callback supplying an interface is the one named in the
-- declaration's earlier bindings. Caller locals are not available here.
theorem earlierTarget {r bs expr h} (hit : queryHead r bs expr = some (some h)) :
    ∃ q f call callee name b, ungroup expr = some q ∧ child q "callee" = some f ∧
      r.atPrefix bs f = some .query ∧ queryCall q = some call ∧
      child call "callee" = some callee ∧ ungroup callee = some name ∧
      bs.findName (header name).name = some b ∧ b.meaning = .target h := by
  simp only [queryHead,Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at hit
  obtain ⟨_|b',qbind,fin⟩ := hit
  · simp at fin
  dsimp only at fin
  split at fin <;> try contradiction
  simp only [Option.some.injEq] at fin
  subst h
  simp only [queryBinding,callbackName,Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at qbind
  obtain ⟨q,body,_,_,f,outer,k,head,rest⟩ := qbind
  cases k <;> try solve | simp at rest
  simp only [Option.bind_eq_some_iff] at rest
  obtain ⟨name0,⟨call,shape,callee,inner,name,grouped,_,_,eq⟩,b,earlier,last⟩ := rest
  cases eq
  split at last
  · simp at last
  cases last
  exact ⟨q,f,call,callee,name0,b',body,outer,head,shape,inner,grouped,earlier,by assumption⟩

-- The omission branch keeps both the answer and every use required
-- to check it. It cannot invent a default from the expected return.
theorem omittedChoice {r bs expr v notes}
    (ok : dependentChoice r bs expr none = some (some (v,notes))) :
    (∃ h, queryHead r bs expr = some (some h)) ∧ r.read bs expr = some (v,notes) ∧ v.ground.isSome := by
  simp only [dependentChoice,Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨_|h,head,rest⟩ := ok
  · simp at rest
  dsimp only at rest
  split at rest
  · simp at rest
  split at rest
  · simp at rest
  simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at rest
  obtain ⟨⟨a,ns⟩,read,value,chosen,rfl,rfl⟩ := rest
  obtain ⟨eq,ty⟩ := omittedDefault chosen
  cases eq
  exact ⟨⟨h,head⟩,read,ty⟩

-- With an override only the interface is used. Even a default
-- operand with an invalid application cannot erase this choice.
theorem suppliedChoice {r bs expr x v notes}
    (ok : dependentChoice r bs expr (some x) = some (some (v,notes))) :
    ∃ h ty, queryHead r bs expr = some (some h) ∧ chooseType (some x) (fun _ => none) = some v ∧
      v.ground = some ty ∧ compatibleResult r.lookup h.head.outputs ty = some true ∧
      notes = [] := by
  simp only [dependentChoice,Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨_|h,head,rest⟩ := ok
  · simp at rest
  dsimp only at rest
  split at rest
  · simp at rest
  simp only [Option.bind_eq_some_iff] at rest
  obtain ⟨a,chosen,ty,typed,b,test,use⟩ := rest
  cases b
  · simp at use
  simp only [Option.some.injEq,Prod.mk.injEq,ite_true] at use
  obtain ⟨rfl,rfl⟩ := use
  refine ⟨h,ty,head,chosen,typed,?_,rfl⟩
  cases eq : compatibleResult r.lookup h.head.outputs ty with
  | none => cases ty <;> simp [eq] at test
  | some b => simpa [eq] using test

theorem wrongChoice {r bs expr x h v ty}
    (hit : queryHead r bs expr = some (some h))
    (arg : chooseType (some x) (fun _ => none) = some v)
    (typed : v.ground = some ty) (bad : compatibleResult r.lookup h.head.outputs ty = some false) :
    dependentChoice r bs expr (some x) = some none := by
  simp [dependentChoice,hit,arg,typed,bad]

-- A bad declaration has no candidate, even with an explicit type.
theorem refusedDefault {sig why t} (bad : defaultFault sig = some (why,t))
    (read : Reader) (u : Frontend.Unit) (key : PartC.Site) (clauses : List ThorFrontParse.Tree) :
    scheme read u key sig clauses = none := by
  simp [scheme,bad,guard,bind,Option.bind_eq_none_iff]

-- The erased slot is still present in the written argument order.
-- No runtime input is introduced, and the chosen type becomes visible
-- to the very next field with the query's exact checking obligations.
theorem stagedChoice {read u x f n actual y}
    (dep : ((header f).wire.roles.lookup "default").isSome)
    (ok : stageType read u x f n actual = some (some y)) :
    ∃ expr selected notes, child f "default" = some expr ∧
      dependentChoice read x.bindings expr actual = some (some (selected,notes)) ∧
      x.bindings.add u n selected = some y.bindings ∧ y.cursor = x.cursor+1 ∧
      y.erased = x.erased ++ [x.cursor] ∧ y.inputs = x.inputs ∧ y.notes = x.notes ++ notes := by
  simp only [stageType,dep,ite_true,Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨_,_,_,_,_,_,_,_,answer,⟨expr,written,chosen⟩,step⟩ := ok
  obtain _|⟨v,notes⟩ := answer
  · simp at step
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at step
  obtain ⟨bs,added,rfl⟩ := step
  exact ⟨expr,v,notes,written,chosen,added,rfl,rfl,rfl,rfl⟩

end Production.Standard.General.Source.Raw.Types
