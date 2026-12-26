import ThorParsedPermission

/- Resolve the callee in the caller's project. Read its contract, formals
   and every exit in the defining file. Evaluate actuals, stock and the
   continuation only in the caller's file. -/
namespace ThorParsedTransfer
open ThorParsedChecks
open ThorParsedPermission (Decision)
open ThorSemanticSites
open ThorSemanticContract (Spec actual status exits implements interface)
open ThorSemanticProgram (Diagnostic prior branchCall callerContext heap follow discharged callerIssue)
open ThorFrontResolve (edge)
open ThorFrontProject (resolve Project)
open ThorFrontCatalog (Catalog)
open ThorPermitContract (Exit admit)
open ThorPermitFlow (Op)
set_option maxRecDepth 9000
set_option maxHeartbeats 2400000

def instantiate (u : File) (s : Spec) (call : Nat) (b : Bool) : Option Exit := do
  let args ← group u call "args"
  guard (kind u call == "Call" && args.length == s.arity && args.all (fun a => kind u a == "Ident"))
  return ⟨b,← s.claims.mapM (actual u args b),[]⟩

def link (c : Catalog) (p : Project) (f : Nat) (u : File) (call : Nat)
    (h : ThorRegions.Heap) : Option (Except Diagnostic (List Exit)) := do
  let i ← edge u.l call "callee"
  let (j,d,x) ← resolve c p (f,i)
  let v ← sheet c p j
  let s ← ThorSemanticContract.read v d
  guard (x == s.slot && s.declaration == d)
  let ps ← exits v s
  if !ps.all (implements s) then
    return .error (.contract,⟨location j v s.mark,location j v s.mark,.contract⟩)
  let zs ← ps.mapM fun path => status path >>= instantiate u s call
  if !zs.all (admit h {} (interface s) []) then
    return .error (.caller,⟨location f u call,location j v s.mark,.contract⟩)
  return .ok zs

theorem verified {c p f u call h zs} (ok : link c p f u call h = some (.ok zs)) :
    ∃ i j v s ps, edge u.l call "callee" = some i ∧
      resolve c p (f,i) = some (j,s.declaration,s.slot) ∧ sheet c p j = some v ∧
      ThorSemanticContract.read v s.declaration = some s ∧ exits v s = some ps ∧
      (∀ path ∈ ps, implements s path) ∧
      ps.mapM (fun path => status path >>= instantiate u s call) = some zs ∧
      ∀ z ∈ zs, admit h {} (interface s) [] z := by
  simp only [link,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨i,a,⟨j,d,x⟩,r,v,fromV,s,hs,g,guarded,ps,out,b⟩ := ok
  simp only [guard,Bool.and_eq_true,beq_iff_eq] at guarded
  have eq : x = s.slot ∧ s.declaration = d := by split at guarded <;> simp_all
  obtain ⟨ex,ed⟩ := eq; subst x; subst d
  split at b
  · cases b
  · rename_i all
    obtain ⟨_,zsMap,done⟩ := Option.bind_eq_some_iff.mp b
    split at done
    · cases done
    · rename_i yes
      cases done
      exact ⟨i,j,v,s,ps,a,r,fromV,hs,out,by simpa using all,zsMap,by simpa using yes⟩

def resumeAt (f : Nat) (u : File) (stmt call : Nat) (neg : Bool)
    (tail : List Nat) (ops : List Op) (zs : List Exit) : Option Decision := do
  let tails ← zs.mapM (follow u stmt call neg tail ops)
  match ThorSemanticEffects.decidePaths callerContext tails.flatten with
  | some e => return .reject (.caller,issue f (callerIssue u e))
  | none =>
    if tails.flatten.all (discharged zs) then return .allow
    return .reject (.caller,⟨location f u call,location f u call,.outstanding⟩)

theorem resumes {f u stmt call neg tail ops zs}
    (ok : resumeAt f u stmt call neg tail ops zs = some .allow) :
    ∃ ts, zs.mapM (follow u stmt call neg tail ops) = some ts ∧
      ∀ path ∈ ts.flatten, ThorPermitFlow.Legal callerContext path ∧ discharged zs path := by
  obtain ⟨ts,tsMap,done⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨ts,tsMap,?_⟩
  split at done
  · cases done
  · split at done
    · rename_i dis
      exact fun path mem => ⟨(ThorSemanticEffects.legal ..).mp (by assumption) path mem,
        List.all_eq_true.mp dis path mem⟩
    · cases done

def transfer (c : Catalog) (p : Project) (f : Nat) (u : File) (stmt : Nat) : Option Decision := do
  let block ← u.w[stmt]?.bind (·.parent)
  guard (kind u block == "Block")
  let xs := children u block
  let n := xs.idxOf stmt
  guard (xs[n]? == some stmt)
  let ops ← (xs.take n).mapM (prior u)
  let (call,neg) ← branchCall u stmt
  match ThorPermitFlow.check callerContext {} ops with
  | .error e => return .reject (.caller,issue f (callerIssue u e))
  | .ok before =>
    match ← link c p f u call (heap before.stock) with
    | .error e => return .reject e
    | .ok zs => resumeAt f u stmt call neg (xs.drop (n+1)) ops zs

theorem continuations {c p f u stmt} (ok : transfer c p f u stmt = some .allow) :
    ∃ block n ops call neg before zs ts,
      u.w[stmt]?.bind (·.parent) = some block ∧
      (children u block)[n]? = some stmt ∧
      ((children u block).take n).mapM (prior u) = some ops ∧
      branchCall u stmt = some (call,neg) ∧
      ThorPermitFlow.check callerContext {} ops = .ok before ∧
      link c p f u call (heap before.stock) = some (.ok zs) ∧
      zs.mapM (follow u stmt call neg ((children u block).drop (n+1)) ops) = some ts ∧
      ∀ path ∈ ts.flatten, ThorPermitFlow.Legal callerContext path ∧ discharged zs path := by
  simp only [transfer,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨block,atBlock,_,_,_,pos,ops,pri,⟨call,neg⟩,br,rest⟩ := ok
  split at rest
  · cases rest
  · rename_i before yes
    obtain ⟨answer,invoked,more⟩ := Option.bind_eq_some_iff.mp rest
    cases answer with
    | error e => cases more
    | ok zs =>
      obtain ⟨ts,tsMap,all⟩ := resumes more
      refine ⟨block,_,ops,call,neg,before,zs,ts,Option.bind_eq_some_iff.mpr atBlock,?_,pri,br,yes,invoked,tsMap,all⟩
      simp [guard] at pos
      exact pos
end ThorParsedTransfer
