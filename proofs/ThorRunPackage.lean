import ThorRunInput

/- Closed descendant imports, one source unit per folder. Each wrapper
   calls the next package and optionally adds a literal. The leaf may
   observe the length of #load or the Boolean value of #exists. -/
namespace ThorRunPackage
open ThorInput (Bytes Tokens Edit word scan op pop applyEdits)
open ThorCallParse (tok has semi)
open ThorStaticParse (name eat)
open ThorPackage (File Config Output join replaceQuoted)
open ThorRunParse (Definition)
open ThorReuse (Env Files)

-- Keep the call tree until the entry point. A wrapper first obtains the
-- inner result, then applies its own operations while unwinding the call.
inductive Invocation where
  | leaf (ops : List ThorFresh.Step)
  | wrap (inner : Invocation) (post : List ThorFresh.Step)

def Invocation.call (x : Nat) : Invocation → Nat
  | .leaf ops => ThorFresh.run x ops
  | .wrap inner post => ThorFresh.run (inner.call x) post

def Invocation.steps : Invocation → List ThorFresh.Step
  | .leaf ops => ops
  | .wrap inner post => inner.steps ++ post

theorem wrappers (a : Invocation) (x : Nat) :
    a.steps.foldl ThorFresh.Step.exec x = a.call x := by
  induction a with
  | leaf => exact ThorFresh.execute ..
  | wrap inner post ih =>
    rw [Invocation.steps,List.foldl_append,ih,ThorFresh.execute,Invocation.call]

structure Chain where
  root : Bytes
  procName : Bytes
  invocation : Invocation
  units : List ThorReuse.Unit
  assets : List (Bytes × Bytes)
  outputs : List (Bytes × Bytes)

def selected (c : Config) (f : File) :=
  !f.native && f.selected && ThorPackage.classify c f == some (true,0)

def header (f : File) : Option (ThorPackage.Header × Tokens) := do
  let ts ← tok "package" (← scan f.raw 0 [] [])
  let (pkg,ts) ← name ts
  let (h,r) ← ThorPackage.prefixDecls f ts.length (← tok ";" ts) {pkg}
  guard (h.opened.isEmpty && h.data.isEmpty)
  return (h,r)

def importOne (c : Config) (h : ThorPackage.Header) (next : File) : Option (Bytes × Edit) := do
  let [edge] := h.imports | none
  let some a := edge.alias | none
  guard (ThorOwnerParse.ident a && !edge.selects && edge.folder == next.dir &&
    h.assets.isEmpty)
  return (a,replaceQuoted edge.token (ThorPackage.modulePath c edge))

def start (ts : Tokens) : Option (Bytes × Bytes × Tokens) := do
  let (fn,ts) ← name ts
  let (x,ts) ← name (← eat (← op 58 58 ts) ["proc","("])
  guard (fn != x)
  let rest ← op 45 62 (← eat ts [":","int",")"])
  return (fn,x,← eat rest ["int","{","return"])

def finished (ts : Tokens) := (semi ts).map (·.text) == [[125],[59]]

def terminal (c : Config) (f : File) (h : ThorPackage.Header) (ts : Tokens)
    (assets : Files) : Option Chain := do
  guard h.imports.isEmpty
  let path := join c.root f.src
  let (fn,arg,r) ← start ts
  if h.assets.isEmpty then
    let (terms,r) ← ThorRunParse.formula arg r
    guard (finished r && assets.isEmpty)
    return ⟨path,fn,.leaf terms,[⟨path,f.raw,[],[]⟩],[],[(f.dst,f.raw)]⟩
  let [a] := h.assets | none
  let [(key,content)] := assets | none
  let actual := join c.root (join f.dir a.path)
  let load := a.op == word "load"
  guard (key == actual && (load || a.op == word "exists") && a.key != arg && a.key != fn)
  let r ← eat (← pop arg r) ["+",if load then "len" else "int","("]
  guard (finished (← tok ")" (← pop a.key r)))
  let n ← if load then content.map List.length else some (if content.isSome then 1 else 0)
  let dst ← applyEdits f.raw 0 [replaceQuoted a.token actual]
  return ⟨path,fn,.leaf [.add n],[⟨path,f.raw,[],[actual]⟩],[(a.op,actual)],[(f.dst,dst)]⟩

def chain (c : Config) (assets : Files) : List File → List Bytes → Option Chain
  | f::fs, salt::salts => do
    guard (selected c f)
    let (h,r) ← header f
    if fs.isEmpty then
      guard salts.isEmpty
      return ← terminal c f h r assets
    let next ← fs.head?
    let rest ← chain c assets fs salts
    let (a,edit) ← importOne c h next
    let (fn,arg,r) ← start r
    guard (a != arg && fn != a && ThorCallInput.hex 12 salt)
    let r ← pop rest.procName (← tok "." (← pop a r))
    let r ← tok ")" (← pop arg (← tok "(" r))
    let (extra,r) ← if has r "+" then do
        let (n,r) ← ThorRunParse.literal r.tail
        pure ([ThorFresh.Step.add n],r)
      else pure ([],r)
    guard (finished r)
    let path := join c.root f.src
    let text ← applyEdits f.raw 0 [edit]
    let links := ThorStructured.trailer (word "__thor_" ++ salt ++ [95]) {intrinsics := true} false
    return ⟨path,fn,.wrap rest.invocation extra,⟨path,f.raw,[rest.root],[]⟩::rest.units,
      rest.assets,(f.dst,text ++ links)::rest.outputs⟩
  | _,_ => none

structure Project where
  entry : ThorRunInput.Unit
  path : Bytes
  units : List ThorReuse.Unit
  outputs : List (Bytes × Bytes)
  salt : Bytes
  origin : Option Invocation

def read (c : Config) (fs : List File) (salts : List Bytes) (assets : Files)
    (obs : List (Bytes × Bytes)) : Option Project := do
  let f::fs := fs | none
  let salt::salts := salts | none
  guard (f.dir.isEmpty && selected c f && !c.root.isEmpty &&
    c.root.all (fun x => 32 ≤ x && x ≤ 126 && x != 34 && x != 92) &&
    !c.project.isEmpty && c.project.all (fun x => ThorInput.part x || x == 45))
  let path := join c.root f.src
  if fs.isEmpty then
    guard (salts.isEmpty && assets.isEmpty && obs.isEmpty)
    return ⟨← ThorRunInput.read f.raw path,f.dst,[],[],salt,none⟩
  let next ← fs.head?
  let rest ← chain c assets fs salts
  let (h,ts) ← ThorPackage.prefixDecls f f.raw.length
    (← eat (← scan f.raw 0 [] []) ["package","main",";"]) {pkg := word "main"}
  guard (h.opened.isEmpty && h.data.isEmpty && rest.assets == obs)
  let (a,edit) ← importOne c h next
  let d : Definition := ⟨rest.procName,[],false,0,0,⟨.scalar,[rest.invocation.steps],false⟩⟩
  let q ← ThorRunParse.caller a d ts
  guard (ThorRunOutput.supported q && ThorRunOutput.allExplicit q.job.expr)
  return ⟨⟨q,f.raw,path,[rest.root],[edit]⟩,f.dst,rest.units,rest.outputs,salt,some rest.invocation⟩

def linked (p : Project) :=
  match p.origin with
  | none => p.units.isEmpty
  | some a => decide (p.entry.plan.job.body = (⟨.scalar,[a.steps],false⟩ : ThorFresh.Body))

theorem invoked {p : Project} (ok : linked p) (a : Invocation) (found : p.origin = some a)
    (x : Nat) : p.entry.plan.job.body.spec x = ⟨.scalar,[a.call x]⟩ := by
  simp [linked,found] at ok
  rw [← ThorFresh.fields,ok,← wrappers]
  rfl

def check (env : Env) (c : Config) (fs : List File) (out : List Output) (salts : List Bytes)
    (assets : Files) (obs : List (Bytes × Bytes)) (helper : Bytes) : Bool :=
  match read c fs salts assets obs,out with
  | some p,o::tail =>
      linked p && env.target == join c.system c.arch && p.path == o.path &&
      decide (p.outputs = tail.map (fun t => (t.path,t.raw))) &&
      ThorRunInput.acceptsUnit env ⟨p.salt,helper⟩ p.entry p.units assets o.raw
  | _,_ => false

theorem package_checked {env c fs out salts assets obs helper}
    (ok : check env c fs out salts assets obs helper) :
    ∃ p o tail, read c fs salts assets obs = some p ∧ out = o::tail ∧
      env.target = join c.system c.arch ∧ p.path = o.path ∧
      p.outputs = tail.map (fun t => (t.path,t.raw)) ∧
      (∀ a, p.origin = some a → ∀ x, p.entry.plan.job.body.spec x = ⟨.scalar,[a.call x]⟩) ∧
      ThorRunInput.Bound env ⟨p.salt,helper⟩ p.entry p.units assets o.raw := by
  unfold check at ok
  split at ok
  · rename_i p o tail h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    exact ⟨p,o,tail,h,rfl,ok.1.1.1.2,ok.1.1.2,ok.1.2,invoked ok.1.1.1.1,
      ThorRunInput.unit_checked ok.2⟩
  · contradiction

end ThorRunPackage
