import P3Launch
import P3Send

/- Derive the final Odin command from the delivered entry and settings.
   The platform adapter supplies native-only flags, environment, output
   policy and responses. It cannot select a different verb, program,
   entry, or file/package mode. -/
namespace Production.Delivery.Routing
open PartC
open ThorShipPlan (Action)
open ThorShipCall (Call call retry)
set_option autoImplicit false

structure NativeOptions where
  flags : List String
  environment : List (String × String)
  output : String
  raw : Bool
  deriving DecidableEq

structure Feedback where
  reply : Reply
  notices : List Notice

structure Adapter where
  adapt : Platform → Bundle → NativeOptions
  observe : Attempt → Nat → Call → Bundle → Feedback

structure Image where
  root : Start.Root
  settings : Options
  action : Action
  deriving DecidableEq

def parse (flags : List String) : Option Image := do
  let some ⟨r,.image s⟩ := Start.decode flags | none
  let act ← ThorJoinPlan.actions.find? (fun a => ThorShipPlan.name a == s.command)
  return ⟨r,s,act⟩

theorem lookup (a : Action) :
    ThorJoinPlan.actions.find? (fun x => ThorShipPlan.name x == ThorShipPlan.name a) = some a := by
  cases a <;> decide +kernel

theorem registered {flags i} (ok : parse flags = some i) :
    Start.decode flags = some ⟨i.root,.image i.settings⟩ ∧
      i.settings.command = ThorShipPlan.name i.action := by
  unfold parse at ok
  split at ok <;> try contradiction
  rename_i r s got
  obtain ⟨a,h,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj eq
  have chosen := List.find?_some h
  exact ⟨got,(eq_of_beq chosen).symm⟩

theorem recover (e : Native.Entry) (opts : Options) (a : Action)
    (known : opts.command = ThorShipPlan.name a) :
    parse (e.prefix ++ opts.encode) = some ⟨Start.root e,opts,a⟩ := by
  simp [parse,Start.fixed,known,lookup]

def isFile : Start.Root → Bool
  | .file _ => true
  | .directory _ => false

-- The final path is the one in the generated image. The original
-- overlays have already been consumed at selection and cannot appear
-- as additional inputs to this launch.
def Image.job (i : Image) (p : Platform) : ThorShipInput.Request :=
  ⟨i.action,p.host,i.settings.flags,i.settings.collections,[]⟩

def Image.config (i : Image) (n : NativeOptions) : ThorShipCall.Options :=
  ⟨i.settings.tool,Odin.name i.root,isFile i.root,n.flags,n.environment,n.output,n.raw⟩

abbrev Prepared := ThorShipInput.Request × ThorShipCall.Options

-- A retry removes the separate-module switch. That switch cannot
-- be an entry name. The file switch belongs to the entry prefix.
def Image.usable (i : Image) (n : NativeOptions) : Bool :=
  !i.settings.tool.isEmpty && !(Odin.name i.root).isEmpty &&
  Odin.name i.root != "-use-separate-modules" && !n.flags.contains "-file" &&
  !(i.action == .vet && n.raw)

def prepare (api : Adapter) (p : Platform) (b : Bundle) : Option Prepared := do
  let i ← parse b.flags
  let n := api.adapt p b
  guard (i.usable n)
  return (i.job p,i.config n)

def malformed := "invalid delivered entry or native configuration"

-- Backend.request is total. On invalid settings the internal command
-- state leads directly to a machine failure. It never calls observe,
-- succeeds as generation, or blames the user's source.
def stop (p : Platform) : Prepared :=
  (⟨.check,p.host,[],[],[]⟩,⟨"","",false,[],[],"",true⟩)

def response (api : Adapter) (a : Attempt) (index : Nat) (c : Call) (b : Bundle) : Feedback :=
  match prepare api a.platform b with
  | none => ⟨.failed malformed,[]⟩
  | some _ => api.observe a index c b

def backend (api : Adapter) : Backend where
  request p b := (prepare api p b).getD (stop p)
  run a n c b := (response api a n c b).reply
  notices a n c b := (response api a n c b).notices

theorem invalid {api a b} (bad : prepare api a.platform b = none) :
    execute (sender (backend api)) a b = .failed malformed := by
  apply reached
  let j : Job := ⟨true,0,("",["check",""],[]),b,[]⟩
  refine .next (t := Cursor.command j) ?_ (.next (t := Cursor.retrying j (.failed malformed)) ?_
    (.halt ?_))
  · change start (backend api) a b = _
    simp only [start,backend,bad]
    rfl
  · change Move.next (Cursor.retrying j ((backend api).run a j.index j.command b)) = _
    simp [backend,response,bad]
    rfl
  · rfl

theorem fromBundle {api a b y}
    (done : execute (sender (backend api)) a b = .done y) :
    ∃ i, parse b.flags = some i ∧ i.usable (api.adapt a.platform b) ∧
      (backend api).request a.platform b = (i.job a.platform,i.config (api.adapt a.platform b)) ∧
      y.settings = b.flags ∧ (generationOnly y ↔ i.action = .transpile) := by
  cases h : prepare api a.platform b with
  | none => rw [invalid h] at done; contradiction
  | some x =>
    have req : (backend api).request a.platform b = x := by simp [backend,h]
    have ok := deliveredResult done
    rw [req] at ok
    simp [prepare,guard,Option.bind_eq_some_iff] at h
    obtain ⟨i,hit,usable,rfl⟩ := h
    exact ⟨i,hit,usable,req,ok.2.2.1,generating ok.1⟩

end Production.Delivery.Routing
