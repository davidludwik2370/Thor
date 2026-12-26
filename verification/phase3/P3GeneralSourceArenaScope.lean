import P3GeneralSourceArenaState

namespace Production.Standard.General.Source.Raw.Regional
open PartC (Site Ref Callee)
set_option autoImplicit false

inductive Source where
  | current
  | localName (k : Callee)

-- The explicit case leaves context.allocator untouched. Binding an
-- existing allocator never registers another deferred destructor.
inductive Code where
  | done
  | leave
  | block (body : Code)
  | ensure (body cleanup : Code)
  | next (head rest : Code)
  | acquire (p : Site) (dst : Option Callee) (rest : Code)
  | choose (dst : Option Callee) (src : Source)
  | clear (src : Source)
  | ints (p : Site) (dst : Callee) (count : Int) (src : Source)

abbrev Action (α : Type) := ExceptT (Site × String) (StateT State Option) α
abbrev Outcomes := Site → Nat → Creation

def require {α : Type} : Option α → Action α
  | some v => pure v
  | none => ExceptT.mk fun _ => none

def address (s : State) : Source → Option (Option Ref)
  | .current => some s.current
  | .localName k => s.handles.lookup k

def bindTo (s : State) (dst : Option Callee) (payer : Option Ref) : State :=
  match dst with
  | none => {s with current := payer}
  | some k => {s with handles := (k,payer)::s.handles}

-- Specialize the ordinary fresh-view rule to integer slices. The
-- arena owns the full ticket. The caller sees a mutable projection.
def allocate (s : State) (dst : Callee) (payer : Option Ref) (size : Nat) : Option State := do
  if let some id := payer then guard (region s.regions id).isSome
  guard (size*8 < 2^63)
  if size == 0 then
    return {s with views := (dst,⟨⟨0,0,0⟩,0,true,none⟩)::s.views}
  let (w,t) ← backing s payer s.heap.next ⟨"int-array",List.replicate (size*8) 0,[]⟩
  let v ← if payer.isSome then w.project 0 w.size true else some w
  return {t with views := (dst,v)::s.views}

def run (init : Outcomes) (depth : Nat) : Code → Action Bool
  | .done => pure false
  | .leave => pure true
  | .block body => do
    let parent := (← get).current
    let leave ← run init (depth+1) body
    modify fun s => {s with current := parent}
    return leave
  | .ensure body cleanup => do
    -- Only the context is captured. Ordinary locals are looked up at exit.
    let saved := (← get).current
    let leave ← run init depth body
    let final := (← get).current
    modify fun s => {s with current := saved}
    if ← run init depth cleanup then return ← require none
    modify fun s => {s with current := final}
    return leave
  | .next head tail => do
    if ← run init depth head then return true
    run init depth tail
  | .acquire p dst tail => do
    let s ← get
    let (out,t) ← require (openRegion s p depth s.heap.next (init p s.heap.next))
    set t
    match out with
    | .error msg => throw (p,msg)
    | .ok id =>
      set (bindTo t dst (some id))
      let leave ← run init depth tail
      set (← require (destroy (← get) id))
      return leave
  | .choose dst src => do
    let s ← get
    set (bindTo s dst (← require (address s src)))
    return false
  | .clear src => do
    let s ← get
    let id ← require ((address s src).join)
    set (← require (reset s id))
    return false
  | .ints p dst count src => do
    let s ← get
    let payer ← require (address s src)
    if count < 0 then throw (p,"Invalid slice length for make")
    set (← require (allocate s dst payer count.toNat))
    return false

theorem restore {init d body s t result}
    (ran : (run init d (.block body)).run s = some (.ok result,t)) :
    t.current = s.current := by
  change ((run init (d+1) body).run s).bind _ = _ at ran
  obtain ⟨⟨e,k⟩,_,hit⟩ := Option.bind_eq_some_iff.mp ran
  cases e with
  | error msg =>
    change some (Except.error msg,k) = some (Except.ok result,t) at hit
    cases hit
  | ok stopped =>
    change some (Except.ok stopped,{k with current := s.current}) = some (Except.ok result,t) at hit
    cases hit
    rfl

end Production.Standard.General.Source.Raw.Regional
