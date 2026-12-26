import P3GeneralSourceProcess

/- Demand is a property of a written use in the checked body, not of
   every invocation of that body. Keep both the application site and
   the requesting directive. Propagate lexical and transitive barriers
   separately. This part covers the direct calls with scalar and fixed array operands. -/
namespace Production.Standard.General.Source.Raw.Compile
open PartC (Site Callee)
open Resolved.Core
set_option autoImplicit false

abbrev LocalResults := List (Site × List Item)
abbrev Saved := List ((Callee × Site) × List Item)

-- The same text can request different compile-time calls under
-- different substitutions. An activation sees only its own receipts.
def receipts (saved : Saved) (owner : Callee) : LocalResults :=
  saved.filterMap fun ((k,p),vs) => if k == owner then some (p,vs) else none

theorem isolated {a b : Callee} (other : a ≠ b) (p vs saved) :
    receipts (((a,p),vs)::saved) b = receipts saved b := by
  simp [receipts,other]

theorem localLookup (k p) (saved : Saved) :
    (receipts saved k).lookup p = saved.lookup (k,p) := by
  induction saved with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨⟨h,q⟩,vs⟩
    by_cases same : h = k
    · subst h; simp [receipts,List.lookup,beq_iff_eq] at ih ⊢
      have eq : ((k,p) == (k,q)) = (p == q) := by
        apply Bool.eq_iff_iff.mpr
        simp
      rw [eq,ih]
    · have diff : ((k,p) == (h,q)) = false := by simp [Ne.symm same]
      simp [receipts,List.lookup,beq_iff_eq,same,diff] at ih ⊢
      exact ih
abbrev Guards := List (Operand × Bool)

def mode (cmd : Argv.Command) : Staging.Mode :=
  match cmd.comptime with
  | "override" => .override
  | "aggressive" => .aggressive
  | "required" => .required
  | _ => .normal

theorem optional (cmd : Argv.Command) (pureFn : Bool) :
    (Staging.schedule (mode cmd) (cmd.flags.contains "-debug") true .optional
      ⟨pureFn,true,true,true,1,true,true,[]⟩ == .execute .value) =
    Stage.enabled (Stage.mode cmd) pureFn := by
  unfold mode Stage.mode
  split <;> split <;> try split
  all_goals cases pureFn <;> simp_all [Stage.enabled,Staging.schedule]

def barrier : Operand → Bool
  | .dispatch _ _ _ x xs | .unwrap _ x xs => barrier x || xs.any barrier
  | .directive _ force x => !force || barrier x
  | .choice _ xs _ | .call _ xs | .series _ _ xs | .compute _ _ xs => xs.any barrier
  | _ => false

variable {s : Universe} {cmd : Argv.Command}

def crosses (rs : Body.Rows s cmd) (k : Callee) :=
  let cone := Body.needed rs k
  rs.any fun r => cone.contains r.key && r.uses.any (fun u => barrier u.operand)

theorem transitive {rs : Body.Rows s cmd} {k r u} (mem : r ∈ rs)
    (live : r.key ∈ Body.needed rs k) (hit : u ∈ r.uses) (stop : barrier u.operand) :
    crosses rs k := by
  exact List.any_eq_true.mpr ⟨_,mem,Bool.and_eq_true_iff.mpr
    ⟨List.contains_iff_mem.mpr live,List.any_eq_true.mpr ⟨_,hit,stop⟩⟩⟩

-- A forbidden native entry is a real guarded request. Do not invent
-- a procedure for it, run its arguments, or reject it in a dead arm.
inductive JobTarget where
  | invoke (d : Direct)
  | console (site : Site)

def JobTarget.atCall : JobTarget → Site
  | .invoke d => d.atCall
  | .console p => p

def JobTarget.direct : JobTarget → Option Direct
  | .invoke d => some d
  | .console _ => none

def JobTarget.output : JobTarget → Wiring.Pack
  | .invoke d => d.output
  | .console _ => []

def JobTarget.cone (rs : Body.Rows s cmd) : JobTarget → List Callee
  | .invoke d => Body.needed rs d.head.key
  | .console _ => []

structure Request where
  owner : Callee
  path : Guards
  explicitAt : Option Site
  call : JobTarget
  args : List Operand

def Request.key (j : Request) := (j.owner,j.call.atCall)

def Request.site (j : Request) := j.explicitAt.getD j.call.atCall
def Request.need (j : Request) : Staging.Need :=
  if j.explicitAt.isSome then .explicitValue else .optional

-- Preserve the operand order, including dependencies evaluated before
-- an outer #run. Ordinary calls inside that job execute in the helper.
structure Frame where
  owner : Callee
  path : Guards
  force : Option Site := none
  suppress : Bool := false

def Frame.arm (f : Frame) (x : Operand) (yes : Bool) :=
  {f with path := f.path ++ [(x,yes)]}

def consoleCall : Operand → Option (Site × List Operand)
  | .series ⟨p,.service (.console _),_⟩ _ args => some (p,args)
  | _ => none

-- A receiver's known pure callback may cross the host boundary.
-- An ordinary proc argument cannot. Learning the target while
-- specializing a runtime slot does not make the call itself direct.
def hostCall (c : Direct) :=
  !c.indirect && c.head.inputs.all (Types.callbackEligible ·.param.type)

def scan (m : Staging.Mode) : Operand → Frame → Option (List Request)
  | .input ..,_ | .exact _,_ => some []
  | .directive p true x,f => do
      guard f.force.isNone
      if let some (atOp,args) := consoleCall x then
        return [⟨f.owner,f.path,some p,.console atOp,args⟩]
      guard ((match x with | .call .. => true | _ => false) : Bool)
      scan m x {f with force := some p}
  | .directive _ false x,f => do
      guard f.force.isNone
      scan m x {f with suppress := f.suppress || m != .override}
  | .call c args,f => do
      let inner := {f with force := none, suppress := f.suppress || f.force.isSome}
      let children ← (args.map (scan m)).mapM (· inner)
      if !hostCall c then
        guard f.force.isNone
        return children.flatten
      if f.suppress && f.force.isNone then return children.flatten
      return children.flatten ++ [⟨f.owner,f.path,f.force,.invoke c,args⟩]
  | .dispatch _ _ _ x xs,f => do
      guard f.force.isNone
      let first ← scan m x f
      return first ++ (← (xs.map (scan m)).mapM (· f)).flatten
  | .unwrap _ x xs,f => do
      guard f.force.isNone
      let before ← scan m x f
      -- The optional status is a runtime value. Do not speculate
      -- on fallback calls, but honor explicit jobs as in a runtime if.
      let later ← (xs.map (scan m)).mapM (· {f with suppress := true})
      return before ++ later.flatten
  | .choice _ args paths,f => do
      guard f.force.isNone
      let frames := paths.map (f.arm · true)
      return (← Operand.applyPacks (args.map (scan m)) frames).flatten
  | .series op _ args,f => do
      guard f.force.isNone
      let nested := if op.query then {f with suppress := true} else f
      return (← (args.map (scan m)).mapM (· nested)).flatten
  | .compute op _ args,f => do
      guard f.force.isNone
      let frames ← match op.action,args with
        | .logic b,[x,_] => some [f,f.arm x b]
        | .select,[x,_,_] => some [f,f.arm x true,f.arm x false]
        | _,_ => some (List.replicate args.length f)
      return (← Operand.applyPacks (args.map (scan m)) frames).flatten

def written (rs : Body.Rows s cmd) : Option (List Request) := do
  let lists ← rs.mapM fun r => do
    let uses ← r.uses.mapM fun u =>
      scan (mode cmd) u.operand {owner := r.key,path := u.guards}
    return uses.flatten
  return lists.flatten

-- A fixed-array length has no dependency on its operand's value.
-- A runtime read cannot become a static argument by enclosing it in #run.
def closed (rs : Body.Rows s cmd) (explicitArg : Bool) : Operand → Bool
  | .dispatch .. | .input .. => false
  | .exact _ => true
  | .unwrap s x xs =>
    match s.failure with
    | .panic .. | .fallback .. | .slots .. =>
      explicitArg && closed rs explicitArg x && xs.all (closed rs explicitArg)
    | _ => false
  | .directive _ true _ => true
  | .directive _ false x => mode cmd == .override && closed rs explicitArg x
  | .series ⟨_,.buffer _,_⟩ .. => false
  | .series op _ args => op.query || args.all (closed rs explicitArg)
  | .choice _ args _ | .compute _ _ args => args.all (closed rs explicitArg)
  | .call c args =>
    hostCall c && (explicitArg || c.head.pureFn || Stage.enabled (Stage.mode cmd) false) &&
      (mode cmd == .override || !crosses rs c.head.key) &&
      args.all (closed rs explicitArg)

def Request.directs (j : Request) := j.call.direct.toList ++ j.args.flatMap Operand.targets

def requires (rs : Body.Rows s cmd) (j : Request) :=
  j.directs.flatMap fun c => Body.needed rs c.head.key

def ioSite (rs : Body.Rows s cmd) (j : Request) : Option Site :=
  match j.call with
  | .console p => some p
  | .invoke _ =>
    (j.args.flatMap Check.consoleSites).head? <|> do
      let sites := Check.consoleUses rs
      guard (!sites.isEmpty)
      Check.outputWithin sites (requires rs j)

def facts (rs : Body.Rows s cmd) (j : Request) : Staging.Call :=
  match j.call with
  | .console _ => ⟨false,true,true,true,1,true,true,[.io]⟩
  | .invoke d =>
    let h := d.head
    -- Exact values cross as canonical digits. Their live header and
    -- backing are private to the evaluation, never an inline array codec.
    let portable := h.signature.results.all fun t =>
      (numberKind t).isSome || (Slot.inlineType t).isSome
    ⟨h.pureFn,j.args.all (closed rs j.explicitAt.isSome),
     (Body.choices rs h.key).length == 1,true,h.outputs.length,portable,portable,
     (if crosses rs h.key then [.barrier] else []) ++
     (if (ioSite rs j).isSome then [.io] else [])⟩

def policy (rs : Body.Rows s cmd) (j : Request) :=
  Staging.schedule (mode cmd) (cmd.flags.contains "-debug") true j.need (facts rs j)

-- No optimization mode, including override, can run this request as
-- a host job. Reachability of the request itself is decided separately.
theorem noHostIO {rs : Body.Rows s cmd} {j p} (io : ioSite rs j = some p) :
    policy rs j = if j.explicitAt.isSome then .reject else .retain := by
  have effect : Staging.Effect.io ∈ (facts rs j).effects := by
    cases h : j.call <;> simp [facts,h,io]
  have blocked (scratch : Bool) :
      (facts rs j).effects.all (Staging.allowed (mode cmd) scratch) = false := by
    cases h : (facts rs j).effects.all (Staging.allowed (mode cmd) scratch) with
    | false => rfl
    | true =>
      have forbidden := List.all_eq_true.mp h _ effect
      simp [Staging.allowed] at forbidden
  cases forced : j.explicitAt <;> simp [policy,Staging.schedule,blocked,Request.need,forced]

theorem arguments {rs : Body.Rows s cmd} {j d} (ok : policy rs j = .execute d) :
    (∀ x ∈ j.args, closed rs j.explicitAt.isSome x) ∧
      ∃ c, j.call = .invoke c ∧ (Body.choices rs c.head.key).length = 1 := by
  simp only [policy,Staging.schedule] at ok
  split at ok
  · contradiction
  · split at ok
    · rename_i h
      cases e : j.call with
      | console p => simp [facts,e,Staging.allowed] at h
      | invoke c =>
        simp only [facts,e,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
        exact ⟨h.1.1.1.1.2,c,rfl,h.1.1.1.2⟩
    · split at ok <;> contradiction

end Production.Standard.General.Source.Raw.Compile
