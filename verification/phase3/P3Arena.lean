import P3Plan

/- Logical lifetime of growing arenas. The ambient allocator is the
   most recent installation. Merely entering a block does not change
   it. Each record stores the identity of the creating allocator.
   Physical pages and allocator layout are not source observations. -/
namespace Production.Standard.Arena
open PartC
set_option autoImplicit false

structure Region where
  site : Site
  depth : Nat
  parent : Option Ref
  management : Window
  blocks : List Window := []

abbrev Stack := List Region

def current (rs : Stack) := rs.head?.map (·.management.base)

def install (rs : Stack) (p : Site) (depth : Nat) (w : Window) : Stack :=
  ⟨p,depth,current rs,w,[]⟩ :: rs

def retain (rs : Stack) (w : Window) : Stack :=
  match rs with
  | [] => []
  | r::more => {r with blocks := w::r.blocks}::more

-- An abstract, private nonempty management cell. Initialization and
-- allocation here use the same successful allocator assumption as make.
def record : Value := ⟨"thor:basic._Scoped_Arena",[0],[]⟩

inductive Action where
  | leave
  | free (site : Site) (storage : Window) (next : Stack)
  | returnTo (site : Site) (parent : Ref) (next : Stack)
  | inconsistent

-- Consume one cleanup at a time. A child management cell came from its
-- parent's arena. Its logical return cannot reclaim an arbitrary block
-- of the parent. The owning arena retains that cell until destruction.
def unwind (depth : Nat) : Stack → Action
  | [] => .leave
  | r::more =>
    if r.depth < depth then .leave
    else if r.depth != depth then .inconsistent
    else match r.blocks with
      | w::ws => .free r.site w ({r with blocks := ws}::more)
      | [] =>
        if r.parent != current more then .inconsistent
        else match r.parent with
          | none => .free r.site r.management more
          | some saved => .returnTo r.site saved (retain more r.management)

end Production.Standard.Arena
