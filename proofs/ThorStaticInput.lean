import ThorCaller

namespace ThorStaticInput
open ThorInput (word Bytes Edit Tokens pop op scan applyEdits)
open ThorOwnerParse (value headMain)
open ThorCallParse (tok has semi)
open ThorStaticParse
open ThorChecks ThorStatic ThorDuties

structure Plan where
  change : List Edit
  metaImport : Bool
  program : Program

def api (w : Bytes) (method : String) (ts : Tokens) := do
  eat (← pop w ts) [".",method,"("]

def one (w : Bytes) (method : String) (arg : Bytes) (ts : Tokens) := do
  tok ")" (← pop arg (← api w method ts))

def cellOps (w c g : Bytes) (kind : VetTickets.Kind) : Nat → Tokens → Option (List Op)
  | 0,_ => none
  | fuel+1,ts => do
    if has ts "}" then
      guard (semi ts.tail).isEmpty
      return []
    let t : VetTickets.Ticket := ⟨2,kind⟩
    let (a,ts) ← if has ts "_" then do
      pure (Op.access t false,← one w "get" g (← eat ts ["_","="]))
    else if has (ts.drop 2) "unlock" then
      pure (Op.close t,← one w "unlock" g ts)
    else if has (ts.drop 2) "set" then do
      let x::ts ← tok "," (← pop g (← api w "set" ts)) | none
      let _ ← value x
      pure (Op.access t true,← tok ")" ts)
    else pure (Op.close ⟨1,.strong⟩,← one w "release" c ts)
    return a::(← cellOps w c g kind fuel (← boundary ts))

def cell (w : Bytes) (ts : Tokens) : Option Program := do
  let (_,ts) ← headMain ts
  let (c,ts) ← name ts
  let init::ts ← api w "cell" (← op 58 61 ts) | none
  let _ ← value init
  let (g,ts) ← name (← eat ts [")",";"])
  guard ([w,c,g].eraseDups.length == 3)
  let ts ← op 58 61 ts
  let writer := has (ts.drop 2) "lock"
  let kind := if writer then VetTickets.Kind.write else .read
  let ts ← tok ";" (← one w (if writer then "lock" else "read_lock") c ts)
  let events ← cellOps w c g kind (ts.length+1) ts
  return { shared := some (.issue ⟨1,.strong⟩ kind::events) }

-- The admitted worker accesses element zero on both halves.
def validCut (n cut : Nat) := 0 < cut && cut < n

theorem partition {n cut} (ok : validCut n cut = true) :
    0 < cut ∧ 0 < n-cut ∧
    ∀ i j, i < cut → j < n-cut → i < n ∧ cut+j < n ∧ i ≠ cut+j := by
  simp [validCut] at ok
  refine ⟨ok.1,by omega,fun i j => VetWorkers.split_disjoint n cut i j (by omega)⟩

def splitWorker (w : Bytes) (ts : Tokens) : Option Program := do
  let (s,ts) ← signature ts
  guard (!s.arg.isEmpty && s.flag.isEmpty && !s.returns && s.dst.isEmpty && !s.table)
  let ts ← eat (← pop s.arg ts) ["[","0","]"]
  let k::ts ← op 43 61 ts | none
  let _ ← value k
  let (_,ts) ← headMain (semi (← tok "}" (semi ts)))
  let (data,ts) ← name ts
  let n::ts ← eat (← op 58 61 ts) ["make","(","[","]","int",","] | none
  let n ← count n
  let (job,ts) ← name (← eat ts [")",";"])
  guard ([w,s.fn,data,job].eraseDups.length == 4)
  let cut::ts ← tok "," (← pop data (← api w "split_write" (← op 58 61 ts))) | none
  let cut ← count cut
  guard (validCut n cut)
  let ts ← eat (← pop s.fn (← tok "," ts)) [")",";"]
  let joined := !has ts "delete"
  let ts ← if joined then one w "wait" job ts else deletion data ts
  let ts ← tok ";" ts
  let ts ← if joined then deletion data ts else one w "wait" job ts
  guard (semi (← tok "}" (semi ts))).isEmpty
  let tail := if joined then [Task.wait 0,.access 0 true] else [.access 0 true,.wait 0]
  return { tasks := .start 0 0 true false false true :: tail,
           plain := [.make 0 0 (List.replicate n 0),.release 0 0] }

def read (src : Bytes) : Option Plan := do
  let ts ← eat (← scan src 0 [] []) ["package","main",";"]
  if has ts "import" then
    let (w,ts) ← name ts.tail
    let ts ← eat ts ["\"thor:workers\"",";"]
    let p ← if has ts "main" then cell w ts else splitWorker w ts
    return ⟨[],false,p⟩
  let (proc,ts) ← parse ts
  let (_,ts) ← headMain ts
  let program ← if proc.sig.table then ThorCaller.table proc ts else ThorCaller.direct proc ts
  return ⟨[proc.change],program.invocation.isSome && !proc.sig.arg.isEmpty,program⟩

def render (src nonce : Bytes) (plan : Plan) : Option Bytes := do
  guard (ThorCallInput.hex 12 nonce)
  let code ← applyEdits src 0 plan.change
  return code ++ ThorStructured.trailer (word "__thor_" ++ nonce ++ [95])
    {intrinsics := plan.metaImport} false

def derive (src : Bytes) : Option Plan := do
  let plan ← read src
  guard (failure plan.program == none)
  return plan

def accepts (src dst nonce : Bytes) : Bool :=
  match derive src with
  | none => false
  | some plan => decide (render src nonce plan = some dst)

def Bound (src dst nonce : Bytes) :=
  ∃ plan, read src = some plan ∧ render src nonce plan = some dst ∧ Sound plan.program ∧
    ∃ ops s, code plan.program = some ops ∧ ThorUnwind.leave ops = some (s,ThorLifetime.blank) ∧
      ∀ flags r, ThorLifetime.finish true (ThorLive.observe r) (ThorLive.translate r)
        ((native flags (ops.map required)).map Prod.snd) = some (s,ThorLifetime.blank)

theorem checked {src dst nonce} (ok : accepts src dst nonce = true) : Bound src dst nonce := by
  unfold accepts at ok
  split at ok
  · contradiction
  · rename_i plan h
    simp [derive,guard,Option.bind_eq_some_iff] at h
    have sound := (decision _).mp h.2
    exact ⟨plan,h.1,of_decide_eq_true ok,sound,preserved sound⟩

theorem refused {src plan i} (readable : read src = some plan)
    (bad : failure plan.program = some i) (dst nonce) :
    ¬Sound plan.program ∧ accepts src dst nonce = false := by
  exact ⟨(diagnostic _).mp ⟨i,bad⟩,by simp [accepts,derive,readable,bad,guard]; rfl⟩

def packageCheck (c : ThorPackage.Config) (fs : List ThorPackage.File)
    (out : List ThorPackage.Output) (hints : List ThorPackage.Hint)
    (obs : List (Bytes × Bytes)) : Bool :=
  match fs,out,hints,obs with
  | [f],[o],[h],[] =>
    f.dir.isEmpty && !f.native && f.selected && ThorPackage.classify c f == some (true,0) &&
      f.dst == o.path && accepts f.raw o.raw h
  | _,_,_,_ => false

theorem package_checked {c f o h}
    (ok : packageCheck c [f] [o] [h] [] = true) :
    f.dir = [] ∧ f.native = false ∧ f.selected = true ∧
    ThorPackage.classify c f = some (true,0) ∧ f.dst = o.path ∧ Bound f.raw o.raw h := by
  simp [packageCheck] at ok
  exact ⟨ok.1.1.1.1.1,ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,ok.1.2,
    checked (src := f.raw) (dst := o.raw) (nonce := h) (by simpa using ok.2)⟩

end ThorStaticInput
