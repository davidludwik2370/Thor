import P3Station

namespace Production.Standard.Provision.Process.Driver
open PartC Native
open ThorInput (Bytes)
open ThorShipCall (Call)
open Delivery.Child (Capture)
set_option autoImplicit false

variable {S W : Type} {code : S → Command S W} {service : Service}
variable {p : Platform} {ctx : Context} {c : Call} {files : Tree} {img : Binary} {r : Return}

theorem onlyBuild (hit : r.product c = some img) :
    c.2.1.head? = some "build" ∧ r.status = .exit 0 ∧ r.timedOut = false ∧
    r.oversized = false ∧ img.contents ≠ [] ∧ Scope.bytes img.contents ∧
    ∃ out, r.output = some out ∧ out.path.isEmpty = false ∧
      img = ⟨out.path,out.file.bytes⟩ := by
  simp [Return.product,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨⟨verb,status,clock,size⟩,output,file,name,rfl⟩ := hit
  exact ⟨verb,status,clock,size,output.file.physical.1,output.file.physical.2,_,file,by simpa using name,rfl⟩

def Synthetic : Action → Prop
  | .invoke _ | .linked _ => True
  | _ => False

theorem noShortcut {op : Pulse S W} {a next}
    (event : carry ctx op = .advance (some a) next) (forbidden : Synthetic a) : False := by
  cases op <;> try contradiction
  rename_i effect state
  cases effect with
  | none => cases event
  | some eventType =>
    cases eventType <;> cases event <;> contradiction

theorem launched {state next}
    (hit : drive service code state = .advance (some (.invoke c)) next) :
    ∃ ctx q files resume, state = .user ctx q ∧ code q = .invoke c resume ∧
      ctx.selected = some files ∧ next = .done ctx files c resume := by
  cases state with
  | user ctx q =>
    simp only [drive] at hit
    split at hit
    · exact (noShortcut hit trivial).elim
    · rename_i call resume step
      split at hit <;> try contradiction
      rename_i files selected
      cases hit
      exact ⟨ctx,q,files,resume,rfl,step,selected,rfl⟩
  | done ctx files cmd resume =>
    simp only [drive] at hit
    cases h : (result service ctx cmd files).bind (Return.product cmd) <;> rw [h] at hit <;> cases hit

theorem linked {state next}
    (hit : drive service code state = .advance (some (.linked img)) next) :
    ∃ ctx files call resume res bytes,
      state = .done ctx files call resume ∧
      binary ctx.platform call.1 = some bytes ∧ bytes ≠ [] ∧ Scope.bytes bytes ∧
      service bytes ctx.platform ctx.index ctx.cwd call files = some res ∧
      res.product call = some img ∧ next = .user ctx.after (resume (some res)) := by
  cases state with
  | user ctx q =>
    simp only [drive] at hit
    split at hit
    · exact (noShortcut hit trivial).elim
    · split at hit <;> cases hit
  | done ctx files cmd resume =>
    simp only [drive] at hit
    cases rr : result service ctx cmd files with
    | none => simp [rr] at hit
    | some res =>
      rw [rr] at hit
      simp only [Option.bind_some, Pulse.advance.injEq] at hit
      obtain ⟨linked,next⟩ := hit
      obtain ⟨chosen,yes,same⟩ := Option.map_eq_some_iff.mp linked
      cases same
      obtain ⟨bytes,exe,ran⟩ := Option.bind_eq_some_iff.mp rr
      exact ⟨ctx,files,cmd,resume,res,bytes,rfl,exe,(physical exe).2.2.1,
        (physical exe).2.2.2,ran,yes,next.symm⟩

-- The response seen by the isolated sender is the projection of the
-- same process result for the same command and snapshot.
theorem identical (f : Front) (exe : Bytes) (found : binary ctx.platform c.1 = some exe) :
    (adapter service f).launch exe ctx.platform ctx.index ctx.cwd c files =
    (result service ctx c files).map Return.capture := by
  simp [result,found,adapter]

-- An observed invocation determines the next transition, including
-- failure and its continuation. A successful link reveals the exact
-- same bytes and capture in both interpretations.
theorem response {state next}
    (hit : drive service code state = .advance (some (.invoke c)) next) :
    ∃ ctx q files resume, state = .user ctx q ∧ code q = .invoke c resume ∧
      ctx.selected = some files ∧
      let reply := result service ctx c files
      drive service code next =
        .advance ((reply.bind (Return.product c)).map Action.linked)
          (.user ctx.after (resume reply)) := by
  obtain ⟨ctx,q,files,resume,rfl,cmd,snap,rfl⟩ := launched hit
  exact ⟨ctx,q,files,resume,rfl,cmd,snap,rfl⟩

theorem shared (f : Front) {state next after}
    (hit : drive service code state = .advance (some (.invoke c)) next)
    (link : drive service code next = .advance (some (.linked img)) after) :
    ∃ ctx q files resume exe reply,
      state = .user ctx q ∧ code q = .invoke c resume ∧ ctx.selected = some files ∧
      binary ctx.platform c.1 = some exe ∧
      service exe ctx.platform ctx.index ctx.cwd c files = some reply ∧
      (adapter service f).launch exe ctx.platform ctx.index ctx.cwd c files = some reply.capture ∧
      reply.product c = some img ∧ after = .user ctx.after (resume (some reply)) := by
  obtain ⟨ctx,q,files,resume,rfl,cmd,snap,rfl⟩ := launched hit
  obtain ⟨_,_,_,_,reply,exe,eq,h,_,_,ran,prod,step⟩ := linked link
  cases eq
  exact ⟨ctx,q,files,resume,exe,reply,rfl,cmd,snap,h,ran,by simp [adapter,ran],prod,step⟩

-- Conversely, the final result of a successful isolated send identifies
-- the invocation of the installation's process service, down to its bytes.
theorem last {f : Front} {a : Attempt} {x : Input} {cmd : Argv.Command} {t : Target}
    (ended : Delivery.Child.Ended (adapter service f) a x cmd t) :
    ∃ prior last exe output,
      t.command = some last ∧ t.launches = prior ++ [(last,t.files)] ∧
      last.1 = Origins.tool a.platform cmd ∧ binary a.platform last.1 = some exe ∧
      service exe a.platform prior.length x.cwd last t.files = some output ∧
      output.status = .exit 0 ∧ output.timedOut = false ∧ output.oversized = false := by
  obtain ⟨prior,last,exe,cap,command,launches,tool,resolved,_,_,reply,status,time,size⟩ := ended
  obtain ⟨output,served,rfl⟩ := Option.map_eq_some_iff.mp reply
  exact ⟨_,_,_,_,command,launches,tool,resolved,served,status,time,size⟩

end Production.Standard.Provision.Process.Driver
