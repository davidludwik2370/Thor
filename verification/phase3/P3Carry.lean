import P3ReportProofs
import P3ChildRoute

/- The old Target has no diagnostic channel on success. Reconstruct the
   lost channel from its exact launch log, without accepting an additional
   list of reports or a bound on the number of attempted repairs. -/
namespace Production.Delivery.Child
open PartC Routing
open ThorShipCall (Call)
open Output (Json)
set_option autoImplicit false

open ThorShipCall (retry)
open Production.Standard.Provision (binary)

namespace Report

structure Transcript where
  emitted : List Entry
  information : Option String
  backend : Int
  deriving DecidableEq

def Transcript.prepend (t : Transcript) (ws : List Entry) : Transcript :=
  {t with emitted := ws ++ t.emitted}

def capture (s : Services) (a : Attempt) (n : Nat) (c : Call) (b : Bundle) : Option Capture := do
  let image ← parse b.flags
  let bytes ← binary a.platform c.1
  s.launch bytes a.platform n image.settings.cwd c (b.files ++ b.resources)

def terminal (s : Services) (a : Attempt) (n : Nat) (c : Call) (b : Bundle)
    (r : Capture) (rest : List Invocation) : Option Transcript := do
  guard rest.isEmpty
  let .exit code := r.status | none
  let doc := document c r
  return ⟨(s.batch a n c b r doc).entries ++ (s.sources a b).entries,
          (doc.field "information").text,code⟩

def replay (s : Services) (a : Attempt) (n : Nat) (c : Call) (b : Bundle) :
    List Invocation → Option Transcript
  | [] => none
  | item :: more =>
    if item = (c,b.files ++ b.resources) then
      match capture s a n c b with
      | none => none
      | some r =>
        match (Flags.bind (integration s)).run a n c b with
        | .serial => replay s a (n+1) (serialCall c) b more
        | .collision => replay s a (n+1) (retry c) b more
        | .edits next =>
          let packet := s.batch a n c b r (document c r)
          (replay s a (n+1) c next more).map (·.prepend packet.warnings)
        | .accepted | .rejected _ => terminal s a n c b r more
        | .failed _ => none
    else none

variable {s : Services} {a : Attempt} {n : Nat} {c : Call} {b : Bundle} {t : Target}

theorem obtained {r} (got : Received s a n c b r) : capture s a n c b = some r := by
  obtain ⟨i,bytes,parseOk,tool,_,_,launch⟩ := got
  simp [capture,parseOk,tool,launch]

theorem complete {raw past} (ok : Successful ((Flags.bind (integration s)).run a)
    raw n c b past t) :
    ∃ more result, t.launches = past ++ more ∧
      replay s a n c b more = some result ∧ result.backend = 0 := by
  induction ok with
  | @accepted n c b past done =>
    obtain ⟨r,got,zero,_⟩ := explain done rfl
    let doc := document c r
    refine ⟨[_],⟨(s.batch a n c b r doc).entries ++ (s.sources a b).entries,
      (doc.field "information").text,0⟩,rfl,?_,rfl⟩
    simp only [replay,ite_true,obtained got,done,terminal,zero]
    rfl
  | modules done _ _ _ ih | serial done _ _ _ ih =>
    obtain ⟨r,got,_⟩ := explain done rfl
    obtain ⟨more,result,path,inside,status⟩ := ih
    simp only [List.append_assoc,List.singleton_append] at path
    refine ⟨_,result,path,?_,status⟩
    simp only [replay,ite_true,obtained got,done,inside]
  | @rewrite n c b history modified t done _ _ _ ih =>
    obtain ⟨r,got,_⟩ := explain done rfl
    obtain ⟨more,result,path,inside,status⟩ := ih
    simp only [List.append_assoc,List.singleton_append] at path
    refine ⟨_,result.prepend (s.batch a n c b r (document c r)).warnings,path,?_,status⟩
    simp only [replay,ite_true,obtained got,done,inside,Option.map_some]

-- The sender fixes the initial command. A complete transcript is unique,
-- even for two equal commands in the same log with different file views.
def start (s : Services) (a : Attempt) (b : Bundle) (log : List Invocation) :=
  let request := (Flags.bind (integration s)).request a.platform b
  (ThorShipCall.call request.1 request.2).bind (fun c => replay s a 0 c b log)

theorem delivered (done : execute (sender (Flags.bind (integration s))) a b = .done t)
    (ran : t.command ≠ none) :
    ∃ result, start s a b t.launches = some result ∧ result.backend = 0 ∧
      ∀ other, start s a b t.launches = some other → other = result := by
  have receipt := (deliveredResult done).1
  unfold Launched at receipt
  split at receipt
  · subst t; exact False.elim (ran rfl)
  · rename_i cmd launch
    obtain ⟨more,result,path,read,status⟩ := complete receipt
    have eq : start s a b t.launches = some result := by
      simp only [start,path,launch]
      exact read
    exact ⟨result,eq,status,fun _ alt => Option.some.inj (alt.symm.trans eq)⟩

end Report
end Production.Delivery.Child
