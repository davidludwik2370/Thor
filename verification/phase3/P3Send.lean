import P3Delivery

/- The last pass requests a command from effective settings, then consumes
   backend responses one at a time. No reply or retry bound is supplied
   by the proof. Model a retry separately from a new compiler invocation. -/
namespace Production.Delivery
open PartC
open ThorShipCall (Call call retry)
set_option autoImplicit false

structure Backend where
  request : Platform → Bundle → ThorShipInput.Request × ThorShipCall.Options
  run : Attempt → Consumer
  notices : Attempt → Nat → Call → Bundle → List Notice

structure Job where
  raw : Bool
  index : Nat
  command : Call
  bundle : Bundle
  past : List Invocation

def Job.launched (j : Job) : List Invocation :=
  j.past ++ [(j.command,j.bundle.files ++ j.bundle.resources)]

def Job.again (j : Job) (c : Call) (b : Bundle) : Job :=
  ⟨j.raw,j.index+1,c,b,j.launched⟩

def Job.changeable (j : Job) : Prop :=
  j.raw = false ∧ strict j.command = false ∧ fatal j.command = false

def editable (a b : Bundle) :=
  b.flags = a.flags ∧ b.hostTrace = a.hostTrace ∧ b.resources = a.resources ∧
    b.files.map Prod.fst = a.files.map Prod.fst

instance (a b : Bundle) : Decidable (editable a b) := by unfold editable; infer_instance

inductive Cursor where
  | files (b : Bundle)
  | command (j : Job)
  | retrying (j : Job) (r : Reply)

def start (api : Backend) (a : Attempt) (b : Bundle) : Move Cursor Target :=
  let opts := api.request a.platform b
  match call opts.1 opts.2 with
  | none => .halt (.done (finish b none []))
  | some c => .next (.command ⟨opts.2.raw,0,c,b,[]⟩)

def react (j : Job) (ds : List Notice) : Reply → Move Cursor Target
  | .accepted => .halt (.done (finish j.bundle (some j.command) j.launched))
  | .collision =>
    if j.raw = false ∧ j.command.2.1.contains "-use-single-module" = false then
      .next (.command (j.again (retry j.command) j.bundle))
    else .halt (.refused ds)
  | .serial =>
    if j.raw = false ∧ serialAllowed j.command then
      .next (.command (j.again (serialCall j.command) j.bundle))
    else .halt (.refused ds)
  | .edits b =>
    if j.raw = false ∧ strict j.command = false ∧ fatal j.command = false then
      if editable j.bundle b then .next (.command (j.again j.command b))
      else .halt (.failed "retry changed build inputs")
    else .halt (.refused ds)
  | .rejected errors => .halt (.refused errors)
  | .failed why => .halt (.failed why)

def sender (api : Backend) : Machine Bundle Target Send where
  State := Cursor
  enter _ := .files
  kind
    | .files _ => .files
    | .command _ => .command
    | .retrying .. => .retry
  step a
    | .files b => start api a b
    | .command j => .next (.retrying j (api.run a j.index j.command j.bundle))
    | .retrying j r => react j (api.notices a j.index j.command j.bundle) r

theorem rawCollision (j : Job) (ds) (raw : j.raw = true) :
    react j ds .collision = .halt (.refused ds) := by simp [react,raw]

theorem singleRetry (j : Job) (ds) :
    react (j.again (retry j.command) j.bundle) ds .collision = .halt (.refused ds) := by
  simp [react,Job.again,retry]

theorem strictEdit (j : Job) (ds b) (stop : ¬j.changeable) :
    react j ds (.edits b) = .halt (.refused ds) := by
  unfold Job.changeable at stop
  simp only [react,ite_eq_right stop]

theorem immutable (j : Job) (ds b) (ok : j.changeable) (changed : ¬editable j.bundle b) :
    react j ds (.edits b) = .halt (.failed "retry changed build inputs") := by
  unfold Job.changeable at ok
  simp only [react,ite_eq_left ok,ite_eq_right changed]

def sameNames (t : Target) (b : Bundle) :=
  t.files.map Prod.fst = (b.files ++ b.resources).map Prod.fst

theorem namesAfterEdit {t a b} (e : editable a b) (h : sameNames t b) : sameNames t a := by
  simp only [sameNames,List.map_append] at *
  rw [h,e.2.2.2,e.2.2.1]

def Accepted (api : Backend) (a : Attempt) (t : Target) : Cursor → Prop
  | .files b =>
    let request := api.request a.platform b
    Launched (api.run a) request.1 request.2 b t ∧
    t.hostTrace = b.hostTrace ∧ t.settings = b.flags ∧ sameNames t b
  | .command j =>
    Successful (api.run a) j.raw j.index j.command j.bundle j.past t ∧
    t.hostTrace = j.bundle.hostTrace ∧ t.settings = j.bundle.flags ∧ sameNames t j.bundle
  | .retrying j r =>
    r = api.run a j.index j.command j.bundle →
      Successful (api.run a) j.raw j.index j.command j.bundle j.past t ∧
      t.hostTrace = j.bundle.hostTrace ∧ t.settings = j.bundle.flags ∧ sameNames t j.bundle

theorem model {api a t} (q : (sender api).State) (h : Runs (sender api) a q (.done t)) : Accepted api a t q := by
  generalize eq : Answer.done t = out at h
  induction h with
  | @halt q y e =>
    subst y
    change Cursor at q
    cases q with
    | files b =>
      change start api a b = _ at e
      simp only [Accepted,Launched]
      simp only [start] at e
      split at e
      · rename_i he
        rw [he]; cases e; exact ⟨rfl,rfl,rfl,rfl⟩
      · contradiction
    | command => contradiction
    | retrying j r =>
      change react j _ r = _ at e
      intro got
      cases r <;> simp only [react] at e
      · cases e; exact ⟨.accepted got.symm,rfl,rfl,rfl⟩
      all_goals (repeat
        first | split at e | cases e)
  | @next q next y e _ ih =>
    have result := ih eq
    change Cursor at q next
    cases q with
    | files b =>
      change start api a b = .next next at e
      simp only [Accepted,Launched]
      simp only [start] at e
      split at e
      · contradiction
      · rename_i he
        rw [he]; cases e; exact result
    | command j =>
      change Move.next (Cursor.retrying j (api.run a j.index j.command j.bundle)) = .next next at e
      cases e; exact result rfl
    | retrying j r =>
      intro got
      change react j _ r = .next next at e
      cases r <;> simp only [react] at e <;> try contradiction
      · split at e
        · rename_i ok
          cases e; exact ⟨.modules got.symm ok.1 ok.2 result.1,result.2⟩
        · contradiction
      · split at e
        · rename_i ok
          cases e; exact ⟨.serial got.symm ok.1 ok.2 result.1,result.2⟩
        · contradiction
      · split at e
        · rename_i ok
          split at e
          · rename_i ed
            cases e
            exact ⟨.rewrite got.symm ok.1 ok.2 result.1,
              result.2.1.trans ed.2.1,result.2.2.1.trans ed.1,namesAfterEdit ed result.2.2.2⟩
          · contradiction
        · contradiction

end Production.Delivery

namespace Production.Delivery
open PartC
set_option autoImplicit false

theorem ran {X Y K} {m : Machine X Y K} {a x y} (h : execute m a x = .done y) :
    Runs m a (m.enter a x) (.done y) := by
  unfold execute at h
  split at h
  · rename_i ex
    rw [← h]; exact Classical.choose_spec ex
  · contradiction

-- A command always refers to the last revision of the actual files.
-- The flag test is made on the original request even if there are
-- arbitrarily many retries. Generation has neither a command nor a log.
theorem deliveredResult {api a b t} (ok : execute (sender api) a b = .done t) :
    let request := api.request a.platform b
    Launched (api.run a) request.1 request.2 b t ∧
    t.hostTrace = b.hostTrace ∧ t.settings = b.flags ∧ sameNames t b ∧
    (if request.1.action = .transpile then generationOnly t ∧ t.files = b.files ++ b.resources
     else ∃ cmd earlier, t.command = some cmd ∧ t.launches = earlier ++ [(cmd,t.files)]) := by
  obtain ⟨done,host,settings,names⟩ := model _ (ran ok)
  refine ⟨done,host,settings,names,?_⟩
  unfold Launched at done
  split at done
  · rename_i none
    simp [(ThorShipCall.noBackend ..).mp none,done,finish,generationOnly]
  · rename_i c someCall
    obtain ⟨last,mid,launched,all,_⟩ := launchLog done
    split
    · rename_i transpile
      rw [(ThorShipCall.noBackend ..).mpr transpile] at someCall
      contradiction
    · exact ⟨last,mid,launched,by simpa using all⟩

end Production.Delivery
