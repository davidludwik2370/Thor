import ThorSemanticEffects

/- Read transfer clauses and body exits independently. For a call, bind
   actuals to formal slots, then check the whole argument set against one
   pre-call state. No contract is trusted as a summary of its own body. -/
namespace ThorSemanticContract
open ThorSemanticSites
open ThorFrontResolve (edge ids)
open ThorSemanticEffects (Code paths sliceType resolved refOf)
open ThorPermitFlow (Path Op Issue)
open ThorPermitContract (Interface Line Exit Env)
open ThorContracts (Permission)
open ThorRegions (Heap)

structure Clause where
  slot : Nat
  arg : Nat
  mode : Permission
  on : Option Bool
  deriving DecidableEq

structure Spec where
  declaration : Nat
  slot : Nat
  proc : Nat
  mark : Nat
  arity : Nat
  result : Option Nat
  claims : List Clause

def named (f : File) (fields : Nat) : Option (List (Nat × Nat)) := do
  let groups ← (children f fields).mapM fun fld => do
    guard (kind f fld == "Field")
    let ty ← edge f.l fld "type"
    let slots := ids f.l fld
    guard (!slots.isEmpty)
    return slots.map (·,ty)
  return groups.flatten

def claim (f : File) (formals : List (Nat × Nat)) (status : Option Nat)
    (n : Nat) : Option Clause := do
  let (call,whenOn) ← if kind f n == "Binary" then do
    guard (op f n == "if")
    let out ← status
    let cond ← edge f.l n "right"
    let neg := kind f cond == "Unary" && op f cond == "!"
    let x ← if neg then edge f.l cond "expr" else some cond
    guard (kind f x == "Ident" && name f x == name f out)
    pure (← edge f.l n "left",some (!neg))
    else some (n,none)
  guard (kind f call == "Call")
  let selector ← edge f.l call "callee"
  guard (kind f selector == "ImplicitSelector")
  let [tag] := children f selector | none
  let [arg] ← group f call "args" | none
  guard (kind f arg == "Ident")
  let [((slot,ty),idx)] := formals.zipIdx.filter (fun p => name f p.1.1 == name f arg) | none
  guard (sliceType f ty)
  let mode ← match name f tag with
    | "consume" => some (Permission.consume whenOn)
    | "take" => some (Permission.take whenOn none)
    | _ => none
  return ⟨slot,idx,mode,whenOn⟩

def read (f : File) (d : Nat) : Option Spec := do
  let [slot] := ids f.l d | none
  let [p] ← group f d "values" | none
  guard (kind f p == "Procedure" && (bytesAt f p).take 4 == ThorInput.word "proc")
  let sig ← edge f.l p "type"
  let params ← named f (← edge f.l sig "params")
  let result ← match edge f.l sig "results" with
    | none => some none
    | some rs => do
      let [(out,t)] ← named f rs | none
      guard (builtin f t "bool" && name f out != "_")
      pure (some out)
  let attrs ← group f d "attributes"
  let all ← attrs.mapM fun a => group f a "elems"
  let [mark] := all.flatten.filter (fun e =>
    (edge f.l e "field").any fun k => name f k == "contract") | none
  let body ← edge f.l mark "value"
  let es ← group f body "elems"
  let claims ← es.mapM (claim f params result)
  guard (!claims.isEmpty && decide (claims.map Clause.slot).Nodup)
  guard (params.all fun (s,t) => builtin f t "bool" || claims.any (·.slot == s))
  return ⟨d,slot,p,mark,params.length,result,claims⟩

def release (f : File) (spec : Spec) (i : Nat) : Option Op := do
  guard (kind f i == "ExpressionStatement")
  let call ← edge f.l i "expr"
  guard (kind f call == "Call" && builtin f (← edge f.l call "callee") "delete")
  let [x] ← group f call "args" | none
  let (_,slot) ← target f x
  guard (spec.claims.any (·.slot == slot))
  return ⟨site f call,.argument slot .release⟩

def body (f : File) (s : Spec) : Nat → Nat → Option Code
  | 0,_ => none
  | n+1,i => do
    let sub := body f s n
    match kind f i with
    | "Block" => return .seq (← (children f i).mapM sub)
    | "ExpressionStatement" => return .now (← release f s i)
    | "Defer" => return .later (← release f s (← edge f.l i "stmt"))
    | "If" =>
      let x ← edge f.l i "cond"
      let test ← if kind f x == "Unary" && op f x == "!" then edge f.l x "expr" else some x
      let (field,_) ← target f test
      guard ((edge f.l i "init").isNone && kind f field == "Field" &&
        builtin f (← edge f.l field "type") "bool")
      let a ← sub (← edge f.l i "body")
      let b ← match edge f.l i "else" with
        | none => some (.seq [])
        | some j => sub j
      return .branch a b
    | "Return" =>
      let xs ← group f i "values"
      if s.result.isNone && xs.isEmpty then return .status (site f i) false
      let [x] := xs | none
      guard (s.result.isSome && (builtin f x "true" || builtin f x "false"))
      return .status (site f i) (name f x == "true")
    | _ => none

def exits (f : File) (s : Spec) : Option (List Path) := do
  let block ← edge f.l s.proc "body"
  let code ← body f s (f.w.length+1) block
  let endPath := if s.result.isSome then none else some (Path.leave (site f block) ⟨false,[],[]⟩)
  let ps ← paths (f.w.length+1) [code] [] [] [endPath]
  let out ← ps.mapM id
  guard (!out.isEmpty)
  return out

def status (p : Path) := (ThorPermitFlow.normal p).map (·.2.status)

def implements (s : Spec) (p : Path) :=
  (status p).any fun b =>
    let acts := (ThorPermitFlow.schedule p []).filterMap ThorPermitFlow.effect
    acts.all (fun x => s.claims.any (·.slot == x.1)) &&
    s.claims.all fun x => decide (ThorPermitFlow.projection x.slot acts =
      if ThorContracts.active x.on b then [.release] else [])

theorem precise {s p} (ok : implements s p) (x) (mem : x ∈ s.claims) :
    ∃ b, status p = some b ∧
      ThorPermitFlow.projection x.slot ((ThorPermitFlow.order p).map ThorPermitFlow.emit
        |>.filterMap ThorPermitFlow.effect) = if ThorContracts.active x.on b then [.release] else [] := by
  have order : ThorPermitFlow.schedule p [] = (ThorPermitFlow.order p).map ThorPermitFlow.emit := by
    simp [ThorPermitFlow.lifo]
  simp only [implements,Option.any_eq_true,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,order] at ok
  obtain ⟨b,h,_,all⟩ := ok
  exact ⟨b,h,all x mem⟩

def interface (s : Spec) : Interface :=
  ⟨s.claims.map (fun x => (x.slot,x.mode)),[],[],s.result.isSome⟩

def actual (f : File) (args : List Nat) (b : Bool) (x : Clause) : Option Line := do
  let h ← resolved f (← args[x.arg]?)
  let ticket := match h with | .ticket _ => true | .borrow _ => false
  return ⟨x.slot,refOf h,ticket,x.mode,[],if ThorContracts.active x.on b then .release else .retain⟩

def atCall (f : File) (s : Spec) (call : Nat) (b : Bool) : Option Exit := do
  guard (kind f call == "Call")
  let callee ← edge f.l call "callee"
  guard (target f callee == some (s.declaration,s.slot))
  let args ← group f call "args"
  guard (args.length == s.arity && args.all (fun a => kind f a == "Ident"))
  return ⟨b,← s.claims.mapM (actual f args b),[]⟩

def decideCall (f : File) (d call : Nat) (heap : Heap) (env : Env) :
    Option (Except Issue (List Exit)) := do
  let s ← read f d
  let ps ← exits f s
  if !ps.all (implements s) then return .error ⟨site f s.mark,site f s.mark,.contract⟩
  let zs ← ps.mapM fun p => do atCall f s call (← status p)
  if !zs.all (ThorPermitContract.admit heap env (interface s) []) then
    return .error ⟨site f call,site f s.mark,.contract⟩
  return .ok zs

theorem bothSides {f d call h e zs} (ok : decideCall f d call h e = some (.ok zs)) :
    ∃ s ps, read f d = some s ∧ exits f s = some ps ∧ (∀ p ∈ ps, implements s p) ∧
      ps.mapM (fun p => status p >>= atCall f s call) = some zs ∧
      ∀ z ∈ zs, ThorPermitContract.admit h e (interface s) [] z := by
  simp [decideCall,Option.bind_eq_some_iff] at ok
  obtain ⟨s,a,ps,b,h⟩ := ok
  split at h
  · cases h
  · rename_i all
    simp [Option.bind_eq_some_iff] at h
    obtain ⟨u,m,done⟩ := h
    split at done
    · cases done
    · rename_i checked
      cases done
      exact ⟨s,ps,a,b,by simpa using all,m,by simpa using checked⟩

theorem caller {f d call h e zs z x} (ok : decideCall f d call h e = some (.ok zs))
    (out : z ∈ zs) (arg : x ∈ z.args) :
    ThorContracts.check h (ThorPermitContract.input e z.args x) x.perm z.status x.path ∧
    ThorPermitContract.commit h z.args x.ref.slot = ThorContracts.after h x.ref.slot x.finish x.ref.slot ∧
    ∀ j ∈ e.workers, j.origin = x.ref.slot → j.joined = false → j.writes = false ∧ x.perm = .read := by
  obtain ⟨_,_,_,_,_,_,all⟩ := bothSides ok
  have adm := all z out
  have ck := ThorPermitContract.checked adm arg
  exact ⟨ck,ThorPermitContract.simultaneous adm arg,ThorContracts.worker_frame
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ck).1).1).1⟩

end ThorSemanticContract
