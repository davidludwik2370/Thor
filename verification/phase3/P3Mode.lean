import P3EnvelopeRoute

/- The settings that affect checks must survive into the *actual*
   argument vector, in order and including duplicates. The projection
   discards the verb and entry by position, not by spelling. -/
namespace Production.Delivery.Routing.Flags.Mode
open PartC
open ThorShipPlan (Action)
open ThorShipCall (Call call retry)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def switches : List String := ["-no-bounds-check","-no-type-assert","-disable-assert",
  "-debug","-o:speed","-o:size","-o:none","-warnings-as-errors","-ignore-warnings"]

def chosen (s : String) := switches.contains s
def project (xs : List String) := xs.filter chosen
def observed (c : Call) := project (c.2.1.drop 2)

theorem skip {p : String → Bool} (xs : List String)
    (h : switches.all p = true) : project (xs.filter p) = project xs := by
  rw [project,List.filter_filter]
  apply List.filter_congr
  intro s _
  cases e : chosen s with
  | false => simp
  | true =>
    have keep := List.all_eq_true.mp h s (List.contains_iff_mem.mp e)
    simp [keep]

-- Only the fixed prefix is needed, even for names containing '=' or
-- whitespace and values spelling other switches.
def different (pre : String) :=
  switches.all fun s => s.toList.take 4 != pre.toList.take 4

theorem attached (pre suffix : String) (long : 4 ≤ pre.toList.length)
    (no : different pre) : chosen (pre ++ suffix) = false := by
  cases hit : chosen (pre ++ suffix)
  · rfl
  have take : (pre ++ suffix).toList.take 4 = pre.toList.take 4 := by
    rw [String.toList_append,List.take_append_of_le_length long]
  have fail := List.all_eq_true.mp no _ (List.contains_iff_mem.mp hit)
  change ((pre ++ suffix).toList.take 4 != pre.toList.take 4) = true at fail
  rw [take] at fail
  simp at fail

theorem app (a : App) : project a.flags = [] := by
  cases a <;> simp only [project,App.flags,List.filter_cons,List.filter_nil] <;>
    try rw [attached _ _ (by decide +kernel) (by decide +kernel)]
  all_goals rfl

theorem mappings (src : Inputs) : project (roots src) = [] := by
  unfold roots
  generalize src.roots.map _ ++ src.foreignRoots = entries
  induction entries with
  | nil => rfl
  | cons h t ih =>
    simp only [project,List.map_cons,List.filter_cons,Odin.flag] at *
    rw [show chosen ("-collection:" ++ h.1 ++ "=" ++ h.2) = false by
        rw [String.append_assoc,String.append_assoc]
        exact attached _ _ (by decide +kernel) (by decide +kernel)]
    exact ih

theorem instrumentationSkipped (os : String) (i : Image) (src : Inputs) :
    project (instrumentation os i src) = [] := by
  unfold instrumentation
  dsimp only
  split
  · simp only [project,List.filter_append]
    have merged (flags : List String) (x : String) : chosen (linker flags x) = false := by
      simp only [linker,String.append_assoc]
      exact attached _ _ (by decide +kernel) (by decide +kernel)
    have h : (src.clangResource.toList.map (linker i.settings.flags)).filter chosen = [] := by
      cases src.clangResource <;> simp [merged]
    repeat' first | split | rw [h] | rfl
  · rfl

theorem selected {i : Image} (os : String) (src : Inputs) (reg : i.action ≠ .publish) :
    project (select os i src) = project i.settings.flags := by
  have yes (a : Action) (m : Bool) : switches.all (keep a m) := by
    cases a <;> cases m <;> decide +kernel
  have ok (c : Bool) : switches.all (retained c) := by cases c <;> decide +kernel
  have separate (x y : List String) : project (x ++ y) = project x ++ project y :=
    List.filter_append _ _
  rw [select,ite_eq_right (by simpa using reg)]
  unfold Flags.project
  simp only [skip _ (ok _),separate,skip _ (yes _ _),app,mappings,instrumentationSkipped,
    List.nil_append,List.append_nil]

theorem user (c : Argv.Command) : project c.flagsForSelection = project c.flags := by
  unfold Argv.Command.flagsForSelection
  apply skip
  generalize c.action = a
  cases a <;> decide +kernel

theorem extra (r : ThorShipInput.Request) (o : ThorShipCall.Options) :
    project (ThorShipCall.extra r o) = [] := by
  have out : chosen ("-out:" ++ o.output) = false :=
    attached _ _ (by decide +kernel) (by decide +kernel)
  unfold ThorShipCall.extra
  simp only [project,List.filter_append]
  repeat' first | split | rfl | simp only [List.filter_cons,List.filter_nil,out,Bool.false_eq_true,ite_false]

theorem first {r o c} (h : call r o = some c) : observed c = project o.flags := by
  obtain ⟨_,_,_,_,argv⟩ := ThorShipCall.handoff h
  unfold observed
  rw [argv]
  change project ((if o.file then ["-file"] else []) ++ (o.flags ++ ThorShipCall.extra r o)) = _
  have separate (x y : List String) : project (x ++ y) = project x ++ project y :=
    List.filter_append _ _
  rw [separate,separate,extra,List.append_nil]
  cases o.file <;> rfl

theorem again {i : Image} {n c} (good : i.usable n) (start : Matches i c) :
    observed (retry c) = observed c := by
  obtain ⟨_,root,_⟩ := start
  rcases c with ⟨cmd,argv,env⟩
  cases argv with
  | nil => simp [Launch.entry] at root
  | cons v rest =>
    cases rest with
    | nil => simp [Launch.entry] at root
    | cons path flags =>
      simp [Launch.entry,guard,Option.bind_eq_some_iff] at root
      obtain ⟨⟨_,_,known⟩,selectedRoot⟩ := root
      have vOk : v ≠ "-use-separate-modules" := by
        intro eq; subst v; simp at known
      have pOk : path ≠ "-use-separate-modules" := by
        have same : Odin.name i.root = path := by rw [← selectedRoot]; split <;> rfl
        simp [Image.usable,same] at good
        exact good.1.1.2
      have separate (x y : List String) : project (x ++ y) = project x ++ project y :=
        List.filter_append _ _
      have unchanged (xs : List String) :
          project (xs.filter (· != "-use-separate-modules")) = project xs :=
        skip _ (by decide +kernel)
      have clear : project ["-use-single-module"] = [] := by decide +kernel
      simp [observed,retry,vOk,pOk,separate,unchanged,clear]

theorem serial {i : Image} {c} (start : Matches i c) : observed (serialCall c) = observed c := by
  obtain ⟨_,root,_⟩ := start
  rcases c with ⟨cmd,argv,env⟩
  cases argv with
  | nil => simp [Launch.entry] at root
  | cons v rest =>
    cases rest with
    | nil => simp [Launch.entry] at root
    | cons path flags =>
      have clear : chosen "-thread-count:1" = false := by decide +kernel
      simp [observed,serialCall,project,clear]

theorem adjusted {i : Image} {n c last}
    (usable : i.usable n) (start : Matches i c) (path : Adjusted c last) :
    observed last = observed c := by
  induction path with
  | same => rfl
  | modules _ _ ih => exact (ih (retryEntry usable start)).trans (again usable start)
  | serial _ _ ih => exact (ih (serialEntry start)).trans (serial start)

theorem dispatched {s : Integration} {a b y} {i : Image}
    (done : execute (sender (bind s)) a b = .done y)
    (image : parse b.flags = some i) (reg : i.action ∈ [Action.build,.run,.vet]) :
    ∃ c, y.command = some c ∧ observed c = project i.settings.flags := by
  obtain ⟨j,hit,usable,req,_⟩ := fromBundle (api := adapter s) done
  cases Option.some.inj (hit.symm.trans image)
  obtain ⟨_,name⟩ := registered image
  have launch := (deliveredResult (api := backend (adapter s)) done).1
  rw [req] at launch
  simp only [Launched] at launch
  split at launch
  · rename_i absent
    have nope : i.action = .transpile := (ThorShipCall.noBackend ..).mp absent
    simp [nope] at reg
  · rename_i c made
    have start := initial name usable made
    obtain ⟨last,_,cmd,_,either⟩ := launchLog launch
    refine ⟨last,cmd,?_⟩
    have n : i.action ≠ .publish := by intro h; simp [h] at reg
    have base := first made
    simp only [adapter,options,image,Option.map_some,Option.getD_some,Image.config,
      selected _ _ n] at base
    exact (adjusted usable start either).trans base

open Scaffold Publication Publication.Mirror Publication.Mirror.Envelope in
theorem fromCaller {p : Parts} {binder m api a x r}
    (binds : p.resolve = Inspection.resolve binder)
    (makes : p.translate = compile (attach m))
    (prints : p.assets = Resources.assets)
    (sends : p.backend = bind api)
    (path : actual (implementation p) a x r) {c}
    (parsed : Argv.parse x.argv = some c)
    (reg : c.action ∈ [Action.build,.run,.vet]) :
    ∃ final, r.delivered.command = some final ∧ observed final = project c.flags := by
  obtain ⟨src,out,_,read,_,_,_,header,_⟩ := connected binds makes prints sends path
  cases Option.some.inj (parsed.symm.trans read)
  have send : execute (sender p.backend) a r.emitted = .done r.delivered := path.2.2.2.2
  rw [sends] at send
  have image := recover out.entry (src.settings a.platform) src.command.action rfl
  rw [← header] at image
  obtain ⟨final,cmd,same⟩ := dispatched send image reg
  exact ⟨final,cmd,same.trans (user src.command)⟩

end Production.Delivery.Routing.Flags.Mode
