import P3Routing

namespace Production.Delivery.Routing
open PartC
open ThorShipCall (Call call retry)
set_option autoImplicit false

-- Additional control flags cannot reinterpret a directory as a file.
theorem control (r : ThorShipInput.Request) (o : ThorShipCall.Options) :
    "-file" ∉ ThorShipCall.extra r o := by
  have different : "-file" ≠ "-out:" ++ o.output := by
    intro eq
    have := congrArg String.toList eq
    simp [show "-file".toList = ['-','f','i','l','e'] from rfl,
      show "-out:".toList = ['-','o','u','t',':'] from rfl] at this
  unfold ThorShipCall.extra
  simp only [List.mem_append,not_or]
  repeat' first | constructor | split | solve | simp [different]

def Matches (i : Image) (c : Call) : Prop :=
  c.1 = i.settings.tool ∧ Launch.entry c = some i.root ∧
  c.2.1.head? = some (Odin.action i.settings)

theorem action {i : Image} (p : Platform) (t : i.action ≠ .transpile)
    (name : i.settings.command = ThorShipPlan.name i.action) :
    ThorShipPlan.verb (ThorShipPlan.name (i.job p).action) (ThorShipCall.testing (i.job p)) =
      Odin.action i.settings ∧ ["check","build","doc"].contains (Odin.action i.settings) := by
  unfold Odin.action
  rw [name]
  simp only [Image.job,ThorShipCall.testing]
  generalize Argv.verb i.settings.flags = check
  cases e : i.action <;> try exact False.elim (t e)
  all_goals cases i.settings.flags.contains "-build-mode:test" <;> first | rfl | exact ⟨rfl,rfl⟩

theorem initial {i : Image} {p n c}
    (name : i.settings.command = ThorShipPlan.name i.action)
    (good : i.usable n)
    (made : call (i.job p) (i.config n) = some c) : Matches i c := by
  have t : i.action ≠ .transpile := by
    intro h
    have no := (ThorShipCall.noBackend (i.job p) (i.config n)).mpr h
    rw [made] at no
    contradiction
  obtain ⟨eq,allowed⟩ := action p t name
  simp only [call,show (i.job p).action ≠ .transpile from t,ite_false,Option.some.injEq] at made
  subst c
  rw [eq]
  simp only [Image.usable,Bool.and_eq_true_iff] at good
  obtain ⟨⟨⟨⟨tool,path⟩,_⟩,mode⟩,_⟩ := good
  refine ⟨rfl,?_,rfl⟩
  have no := control (i.job p) (i.config n)
  change Launch.entry (i.settings.tool,Odin.action i.settings :: Odin.name i.root ::
    ((if isFile i.root then ["-file"] else []) ++ n.flags ++
      ThorShipCall.extra (i.job p) (i.config n)), n.environment) = _
  simp at mode allowed path tool
  cases h : i.root <;> rw [h] at path <;> simp [Odin.name] at path <;>
    simp [Launch.entry,tool,path,allowed,guard,isFile,no,mode,Odin.name]

theorem retryEntry {i : Image} {n c}
    (good : i.usable n) (first : Matches i c) : Matches i (retry c) := by
  obtain ⟨program,root,verb⟩ := first
  rcases c with ⟨cmd,argv,env⟩
  cases argv with
  | nil => contradiction
  | cons v rest =>
    cases rest with
    | nil => simp [Launch.entry] at root
    | cons path flags =>
      simp [Launch.entry,guard,Option.bind_eq_some_iff] at root
      obtain ⟨⟨hasCmd,hasPath,known⟩,selected⟩ := root
      have vOk : v ≠ "-use-separate-modules" := by
        intro eq; subst v; simp at known
      have pOk : path ≠ "-use-separate-modules" := by
        have same : Odin.name i.root = path := by rw [← selected]; split <;> rfl
        simp [Image.usable,same] at good
        exact good.1.1.2
      refine ⟨program,?_,?_⟩
      · simp [Launch.entry,retry,vOk,pOk,hasCmd,hasPath,guard,Option.bind_eq_some_iff]
        exact ⟨known,selected⟩
      · simpa [retry,vOk] using verb

theorem serialEntry {i : Image} {c} (first : Matches i c) : Matches i (serialCall c) := by
  obtain ⟨program,root,verb⟩ := first
  rcases c with ⟨cmd,argv,env⟩
  cases argv with
  | nil => contradiction
  | cons v rest =>
    cases rest with
    | nil => simp [Launch.entry] at root
    | cons path flags =>
      refine ⟨program,?_,verb⟩
      simpa [Launch.entry,serialCall] using root

theorem adjustedEntry {i : Image} {n c last}
    (good : i.usable n) (first : Matches i c) (path : Adjusted c last) : Matches i last := by
  induction path with
  | same => exact first
  | modules _ _ ih => exact ih (retryEntry good first)
  | serial _ _ ih => exact ih (serialEntry first)

-- The last call, including after any number of mapped retries, has
-- exactly the entry, executable and action encoded by the delivered
-- image. Suppressing the backend is possible only for transpilation.
def Sent (i : Image) (y : Target) :=
  if i.action = .transpile then generationOnly y
  else ∃ c before, y.command = some c ∧ y.launches = before ++ [(c,y.files)] ∧ Matches i c

theorem sent {api a b y} (done : execute (sender (backend api)) a b = .done y) :
    ∃ i, parse b.flags = some i ∧
      Start.decode y.settings = some ⟨i.root,.image i.settings⟩ ∧
      i.settings.command = ThorShipPlan.name i.action ∧ Sent i y := by
  obtain ⟨i,hit,usable,req,aligned,gen⟩ := fromBundle done
  obtain ⟨valid,name⟩ := registered hit
  refine ⟨i,hit,by rw [aligned]; exact valid,name,?_⟩
  unfold Sent
  split
  · exact gen.mpr (by assumption)
  · rename_i notGen
    have trace := (deliveredResult done).1
    rw [req] at trace
    simp only [Launched] at trace
    split at trace
    · rename_i absent
      exact False.elim (notGen ((ThorShipCall.noBackend ..).mp absent))
    · rename_i first made
      have original := initial name usable made
      obtain ⟨last,mid,cmd,all,either⟩ := launchLog trace
      refine ⟨last,mid,cmd,by simpa using all,?_⟩
      exact adjustedEntry usable original either

theorem fromInput {api a b y} (e : Native.Entry) (src : Origins.Prepared)
    (settings : b.flags = e.prefix ++ (src.settings a.platform).encode)
    (done : execute (sender (backend api)) a b = .done y) :
    Sent ⟨Start.root e,src.settings a.platform,src.command.action⟩ y := by
  obtain ⟨i,hit,_,_,routed⟩ := sent done
  rw [settings,recover e _ src.command.action rfl] at hit
  cases hit
  exact routed

end Production.Delivery.Routing
