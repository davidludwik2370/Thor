import P3StationOrigin

/- The request number, selected files and working directory are reconstructed
   from the initial request and the log preceding each launch. A command
   never refers to the final tree retroactively. -/
namespace Production.Standard.Provision.Process.Driver
open PartC Native
open ThorShipCall (Call)
set_option autoImplicit false
set_option maxHeartbeats 1200000

def atLog (j : Invocation) (r : Native.Record) : Context :=
  ⟨j.attempt.platform,j.cwd,r.launches.length,r.selected.map Prod.fst⟩

abbrev Point (s : Station) := Cursor s.site.kernel

def Sync (s : Station) (j : Invocation) (r : Native.Record) : Point s → Prop
  | .waiting .. => True
  | .running (.user ctx _) _ => ctx = atLog j r
  | .running (.done ctx _ _ _) _ => ctx.after = atLog j r

def Keeps (s : Station) (j : Invocation) (r : Native.Record) : Instruction (Point s) → Prop
  | .next e t => Sync s j (observe r e) t
  | .memo _ v f => Sync s j r (f v)
  | _ => True

variable {s : Station} {j : Invocation} {log endLog : Native.Record}
  {u v : s.site.kernel.host.direct.State}

theorem retained (a : Option Session) (op : Pulse s.State s.parent.State) :
    Keeps s j log (project (k := s.site.kernel) a (carry (atLog j log) op)) := by
  cases op with
  | advance e q =>
    cases e with
    | none => rfl
    | some action =>
      cases action <;> first | rfl | exact True.intro
  | analysis m next =>
    simp only [carry,project]
    cases account a m with
    | none => exact True.intro
    | some pair =>
      obtain ⟨_,r⟩ := pair
      cases r <;> rfl
  | transfer | exit =>
    simp only [carry,project]
    split <;> exact True.intro
  | memo => rfl
  | fault => exact True.intro

theorem maintained (ok : Sync s j log u) :
    Keeps s j log (s.site.kernel.instruction u) := by
  cases u with
  | waiting => exact True.intro
  | running mode a =>
    change Mode s.State at mode
    change Keeps s j log (project (k := s.site.kernel) a (drive s.compiler s.step mode))
    cases mode with
    | user ctx q =>
      change ctx = atLog j log at ok
      subst ctx
      simp only [drive]
      cases s.step q with
      | step op => exact retained a op
      | invoke c resume =>
        cases sel : log.selected with
        | none => simp [atLog,sel,project,Keeps]
        | some tuple =>
          obtain ⟨tree,flags,locations⟩ := tuple
          simp [atLog,sel,project,Keeps,Sync,observe,record,Action.event,Context.after]
    | done ctx files c resume =>
      change ctx.after = atLog j log at ok
      simp only [drive]
      cases (result s.compiler ctx c files).bind (Return.product c) <;> exact ok

theorem follows (path : Prefix s.site.kernel.host.direct u log v endLog)
    (ok : Sync s j log u) : Sync s j endLog v := by
  induction path with
  | here => exact ok
  | query tick _ ih =>
    have h := maintained ok
    change s.site.kernel.instruction _ = _ at tick
    rw [tick] at h
    exact ih h
  | step tick _ ih =>
    have h := maintained ok
    change s.site.kernel.instruction _ = _ at tick
    rw [tick] at h
    exact ih h

end Production.Standard.Provision.Process.Driver
