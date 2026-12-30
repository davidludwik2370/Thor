import CleanupMachine

namespace Practical.Memory.Unwind
open PartC Production Production.Standard Flow Vetting
open Production.Standard.General hiding origin
open History Safety Practical.Cleanup Program
set_option autoImplicit false

open Order
variable {α : Type}

-- The target records helpers in registration order in each scope.
-- A return crosses every frame. Stops target the named block, whereas
-- a continue may restart only a matching loop.
def frame (f : Frame α) : Frame α := {f with pending := f.pending.reverse}
def encode : Cursor α → Cursor α
  | .run todo pending outer => .run todo pending.reverse (outer.map frame)
  | .drain why pending outer => .drain why pending.reverse (outer.map frame)

def project : Edge α → Edge α
  | .advance pc => .advance (encode pc)
  | .perform a pc => .perform a (encode pc)
  | .finish s => .finish s
  | .invalid => .invalid
  | .trap => .trap

theorem roundtrip (c : Cursor α) : encode (encode c) = c := by
  have inv : frame ∘ (@frame α) = id := by funext f; simp [Function.comp,frame]
  cases c <;> simp [encode,List.map_map,inv]

def leave (sig : Signal) : Order.Stack α → Edge α
  | [] => if sig == .returning || sig == .next then .finish sig else .invalid
  | f::tail =>
    let jump := fun before => Edge.advance (.run (before ++ f.rest) f.pending tail)
    let escape := Edge.advance (.drain sig f.pending tail)
    match f.target with
    | .inner => if sig == .next then jump [] else escape
    | .switch l => if sig == .next || sig == .stop l then jump [] else escape
    | .loop l post =>
      if sig == .next || sig == .again l then jump post
      else if sig == .stop l then jump [] else escape

theorem exit (why : Signal) (outer : Order.Stack α) :
    project (leave why (outer.map frame)) = Order.resume why outer := by
  cases outer with
  | nil => cases why <;> rfl
  | cons f tail =>
    obtain ⟨target,rest,pending⟩ := f
    have inv : frame ∘ (@frame α) = id := by funext f; simp [Function.comp,frame]
    cases target <;> cases why <;>
      simp [leave,Order.resume,frame] <;> (try split) <;> simp_all [project,encode,List.map_map]

def tick (save : α → Option α) (read : Nat → Option Bool) (pick : Bool) : Cursor α → Edge α
  | .drain sig log outer =>
    match log.getLast? with
    | none => leave sig outer
    | some a => .perform a (.drain sig log.dropLast outer)
  | .run [] log outer => .advance (.drain .next log outer)
  | .run (c::rest) log outer =>
    let go := fun xs => Edge.advance (.run (xs ++ rest) log outer)
    let push := fun t b => Edge.advance (.run [b] [] (⟨t,rest,log⟩::outer))
    match c with
    | .skip => go []
    | .action a => .perform a (.run rest log outer)
    | .register a => match save a with
      | none => .invalid
      | some v => .advance (.run rest (log ++ [v]) outer)
    | .thenDo a b => go [a,b]
    | .choose a b => go [if pick then a else b]
    | .flag i want a b => match read i with
      | none => .invalid
      | some v => go [if v == want then a else b]
    | .scope a => push .inner a
    | .switch l a => push (.switch l) a
    | .loop l a p => push (.loop l [p,c]) a
    | .jump why => .advance (.drain why log outer)
    | .trap => .trap

theorem lowered (save : α → Option α) (read pick pc) :
    project (tick save read pick (encode pc)) = Order.next save read pick pc := by
  have inv : frame ∘ (@frame α) = id := by funext f; simp [Function.comp,frame]
  cases pc with
  | drain sig log outer =>
    cases log with
    | nil => exact exit sig outer
    | cons a more =>
      simp [encode,tick,project,List.map_map,inv,Order.next]
  | run todo log outer =>
    cases todo with
    | nil => simp [encode,tick,project,List.map_map,inv,Order.next]
    | cons c rest =>
      cases c <;> simp only [encode,tick,Order.next] <;> (try split) <;>
        simp_all [project,encode,List.map_map,frame]

end Practical.Memory.Unwind
