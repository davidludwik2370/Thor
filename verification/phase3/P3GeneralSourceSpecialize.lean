import P3GeneralSourceOrdered

namespace Production.Standard.General.Source.Raw
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold Resolved.Core
set_option autoImplicit false

namespace Types
def Part.isCallback : Part → Bool
  | .target _ | .family _ => true
  | _ => false

def Part.binding (s : Universe) (a : Part) (param : Field) : Option CallbackBinding := do
  let (provider,h) ← match a with
    | .applied [r] (some h) => do
      guard (r.type == h.head.signature.key && Slot.shaped h.head.signature param.type)
      pure (none,h)
    | _ => do
      let h ← a.atPort param.type
      guard h.head.key.2.isEmpty
      let k := h.head.key.1
      pure (if (declarations s).contains k then some k else none,h)
  let .mk view defaults nested result := param.callback.getD h
  guard (param.type == view.signature.key && nested.isEmpty && result.isNone)
  return ⟨provider,view.pureFn,view.inputs.map fun p => (p.name,p.binder),
    view.outputs.map (·.binder),defaults.map Prod.fst,[]⟩

def routing (s : Universe) (u : Frontend.Unit) (t : Tree) (g : Scheme) (args : List Part)
    (x : Instance) : Option (List (Site × List Nat) × List (Site × CallbackBinding) × List (Site × Site) ×
      Option Rest.Bundle × List Mention) := do
  let (rows,bundle) ← g.plan u t args x
  let mut actual := []
  let mut fixed := []
  let mut reads := []
  let mut passed := []
  for ⟨node,p,a,slots⟩ in rows do
    let .inl slots := slots | do
      let .inr i := slots | none
      if let some param := x.constants.lookup i then
        let cb ← a.binding s param
        reads := (p,← cb.target) :: reads
        fixed := (param.pos,cb) :: fixed
      else if let some (_,v) := x.values.lookup i then
        guard (ScalarInput.bind (.native v.ty) (← a.scalar) == some v)
      else guard a.ground.isSome
      continue
    actual := (p,slots) :: actual
    if a.isCallback || (match a with | .applied [_] (some _) => true | _ => false) then
      let [i] := slots | none
      let param ← x.inputs[i]?
      fixed := (param.pos,← a.binding s param) :: fixed
      passed := (← argumentAt s u node p a [param.type]) :: passed
  -- Fill only absent ports. An explicit nil or runtime expression
  -- retains the interface but cannot acquire a default provider.
  for param in x.inputs do
    if (fixed.lookup param.pos).isSome then continue
    if let some (.mk view defaults nested result) := param.callback then
      guard (nested.isEmpty && result.isNone)
      let provider ← match param.fill with
        | some (.callback (some key)) => some (some key.1,key.2)
        | _ => some (none,[])
      let cb : CallbackBinding := ⟨provider.1,view.pureFn,view.inputs.map fun p => (p.name,p.binder),
        view.outputs.map (·.binder),defaults.map Prod.fst,provider.2⟩
      fixed := (param.pos,cb) :: fixed
  -- Use declaration order even for out-of-order named operands.
  let pairs := (x.inputs ++ x.constants.map Prod.snd).filterMap fun f => (fixed.lookup f.pos).map (f.pos,·)
  guard (pairs.length == fixed.length)
  return (actual.reverse,pairs,reads.reverse,bundle,passed.reverse.flatten)

def applied (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (t : Tree)
    (g : Scheme) (ps : List Part) (x : Instance) : Option (Direct × List Mention) := do
  let d ← declared s a x.declaration
  let (sig,_) ← d.routine
  let (args,fixed,reads,bundle,passed) ← routing s u t g ps x
  let spec : Specialization := ⟨x.choices.map fun p => (p.1.site,p.2),fixed,x.erased,x.values.map Prod.snd⟩
  let .mk h fills _ _ ← prototype d.unit sig x.inputs x.outputs
  let head := {h with key := (x.declaration,← spec.substitution)}
  let omitted ← omittedAt head fills args bundle
  return (⟨site u t,Direct.nameSite u (← child t "callee"),head,args,omitted,
    some spec,bundle,reads,false,x.notes⟩,passed)

def execution (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (t : Tree)
    (g : Scheme) (ps : List Part) : Option Direct := do
  guard ((header t).kind == "Call")
  let x ← g.instantiate (← g.route u t ps)
  -- Value edges check their own transfers during argument placement.
  return (← applied s a u t g ps x).1

theorem sharedChoice {s a u t g ps c} (ok : execution s a u t g ps = some c) :
    ∃ slots x, g.route u t ps = some slots ∧ g.instantiate slots = some x ∧
      applyAt u t (.generic g) ps = some (.applied c.head.outputs x.result) ∧
      c.headerNotes = x.notes ∧ c.head.key.1 = x.declaration ∧ c.head.inputs = x.inputs.map Field.input ∧
      ∃ v, c.selection = some v ∧ v.erased = x.erased ∧ v.values = x.values.map Prod.snd ∧
        v.types = x.choices.map fun p => (p.1.site,p.2) := by
  simp only [execution,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,gate,slots,placed,x,chosen,⟨chosenCall,passed⟩,done,lastCall⟩ := ok
  cases lastCall
  refine ⟨slots,x,placed,chosen,?_⟩
  simp only [applied,bind,Option.bind_eq_some_iff] at done
  obtain ⟨d,_,⟨sig,_⟩,_,⟨args,fixed,reads,bundle,_⟩,_,⟨h,fs,ins,res⟩,shape,done⟩ := done
  simp only [Option.bind_eq_some_iff] at done
  obtain ⟨sub,_,ds,_,_,_,last⟩ := done
  cases last
  simp only [prototype,bind,Option.bind_eq_some_iff] at shape
  obtain ⟨_,_,pureFn,_,_,_,_,_,_,_,same⟩ := shape
  cases same
  simp [guard] at gate
  simp [applyAt,gate,placed,chosen,guard]

end Types
end Production.Standard.General.Source.Raw
