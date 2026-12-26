import P3RevisionLink
import P3EditProofs

namespace Practical.Exit
open PartC Production Production.Native Production.Standard.Final
set_option autoImplicit false

variable {cpu : Processor} {q last : cpu.State} {log r : Record}

def Occurs (cpu : Processor) (q : cpu.State) (log : Record)
    (last : cpu.State) (r : Record) (event : Native.Event) :=
  ∃ before record' after, Prefix cpu q log before record' ∧
    cpu.step before = .next (some event) after ∧
    Prefix cpu after (record record' event) last r

theorem origin {ev} (prop : Record → Prop)
    (sets : ∀ s e, prop (record s e) → prop s ∨ e = ev)
    (path : Prefix cpu q log last r) (seen : prop r) (absent : ¬prop log) :
    Occurs cpu q log last r ev := by
  induction path with
  | here => contradiction
  | query hit _ ih =>
    obtain ⟨a,b,c,p,h,t⟩ := ih seen absent
    exact ⟨a,b,c,.query hit p,h,t⟩
  | @step q log op next last r hit tail ih =>
    by_cases now : prop (observe log op)
    · cases op with
      | none => contradiction
      | some op =>
        obtain rfl := (sets log op now).resolve_left absent
        exact ⟨_,_,_,.here q log,hit,tail⟩
    obtain ⟨a,b,c,p,h,t⟩ := ih seen now
    exact ⟨a,b,c,.step hit p,h,t⟩

theorem linked {image}
    (path : Prefix cpu q log last r)
    (got : r.product = some image) (absent : log.product = none) :
    Occurs cpu q log last r (.linked image) := by
  refine origin (fun s => s.product = some image) ?_ path got (by simp [absent])
  intro s e
  cases e <;> simp [record]
  all_goals grind

theorem launched {child}
    (path : Prefix cpu q log last r)
    (got : child ∈ r.children) (absent : log.children = []) :
    Occurs cpu q log last r (.spawn child) := by
  refine origin (fun s => child ∈ s.children) ?_ path got (by simp [absent])
  intro s e
  cases e <;> simp [record]
  all_goals grind

theorem installed {image}
    (path : Prefix cpu q log last r)
    (got : image ∈ r.published) (absent : log.published = []) :
    Occurs cpu q log last r (.published image) := by
  refine origin (fun s => image ∈ s.published) ?_ path got (by simp [absent])
  intro s e
  cases e <;> simp [record]
  all_goals grind

-- Bind the log to this executable and these original inputs. The relation
-- is an observation of a terminating prefix, with no success restriction.
structure Receipt (cpu : Processor) where
  bin : ThorInput.Bytes
  last : cpu.State
  log : Record
  code : Int
  out : Option Returned

def observed (a : Attempt) (x : Input) (t : Receipt cpu) :=
  cpu.build a.platform Revision.sources buildArgs = some t.bin ∧
  Prefix cpu (cpu.start (initial Revision.sources a x t.bin)) (empty x) t.last t.log ∧
  cpu.step t.last = .exit t.code t.out

theorem identifies {a x} {u v : Receipt cpu} (here : observed a x u) (there : observed a x v) :
    u = v := by
  obtain ⟨built,path,code⟩ := here
  obtain ⟨same,again,done⟩ := there
  have eq := Option.some.inj (built.symm.trans same)
  rw [← eq] at again
  obtain ⟨last,log,result,returned⟩ := Client.sameTerminal path code again done
  cases u; cases v; simp_all only

end Practical.Exit
