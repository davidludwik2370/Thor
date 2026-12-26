import P3Client
import P3Scope

/- Derive entry selection anew after a change of reporting, cache use or
   child arguments. A successful second compile or parse of the source
   is never a premise. Installation.same derives the other profile for grouped commands. -/
namespace Production.Client
open PartC Origins
set_option autoImplicit false

structure Reading (c : Argv.Command) : Prop where
  mode : c.action ∈ [.build,.run,.vet,.check,.transpile]
  options : c.options.all (presentation c.action) = true
  flags : c.flags.all (fun flag => (Argv.collection flag).isSome) = true

theorem Reading.toolDefault {c : Argv.Command} (ok : Reading c) :
    c.last "--odin" = none := by
  unfold Argv.Command.last
  cases h : c.options.reverse.find? (fun f => f.head == "--odin") with
  | none => rfl
  | some f =>
    have mem := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
    have found := List.find?_some h
    have key := eq_of_beq found
    have allow := List.all_eq_true.mp ok.options f mem
    cases op : f.operand <;> simp [presentation,op,key] at allow

variable {p : Platform} {x : Input} {i : Prepared} {env : Scope.Equipment}
  {newArgs : List String} {c : Argv.Command}

theorem samePick (first : Reading i.command) (second : Reading c)
    (entry : c.entry = i.command.entry) (flags : c.flags = i.command.flags) :
    pick p (request {x with argv := newArgs}) c = pick p (request x) i.command := by
  simp only [pick,request,entry,resolve,alternative,rootFor,builtin,tool,
    first.toolDefault,second.toolDefault,Argv.Command.rootFor,Argv.Command.collections,flags]

theorem reselect (old : Scope.Entry env p x i)
    (args : Argv.parse newArgs = some c) (first : Reading i.command) (second : Reading c)
    (entry : c.entry = i.command.entry) (flags : c.flags = i.command.flags)
    (installed : env p (Scope.profile p c)) :
    Scope.Entry env p {x with argv := newArgs} {i with command := c} := by
  refine ⟨?_,old.2.1,old.2.2.1,installed⟩
  obtain ⟨_,cwd,stdin,overlay,files,selected⟩ := Origins.prepared old.1
  have input : Argv.parse (request {x with argv := newArgs}).argv = some c := args
  have world : Physical.effective {x with argv := newArgs} = Physical.effective x := rfl
  simp only [world,prepare,input,ThorShipReads.chain,samePick first second entry flags,selected,
    ThorShipReads.run]
  have a : x.cwd = i.cwd := cwd
  have b : x.stdin = i.stdin := stdin
  have d : x.overlays.map (·.key) = i.overlay := overlay
  simp [request,a,b,d,files]

end Production.Client
