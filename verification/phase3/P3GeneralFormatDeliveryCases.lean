import P3GeneralFormatDelivery
import P3GeneralControlCases

namespace Production.Standard.General.Formatting.Delivery.Tests
open PartC Control Control.Cases Lifetime
set_option autoImplicit false

def buffer : Window := ⟨⟨4,3,0⟩,4,true,some 9⟩
def atBuffer : AccessPath := ⟨slot (key 1) false 0,[],buffer,some 9,[]⟩
def output (view : Window) (full : Bool) : Term Nat :=
  values [view.base.offset,view.size,if full then 1 else 0]

-- A writer may stop in the middle of a UTF-8 sequence. Preserve
-- the prefix already written, and expose exactly that byte range.
theorem partialWrite :
    write (site 5) atBuffer 2 [65,195,169] 2 output =
      some (.located atBuffer (.store (site 5) buffer 2 ⟨"[]u8",[65,195],[]⟩
        (values [2,2,0]))) ∧
    write (site 5) atBuffer 4 [65] 0 output = some (values [4,0,0]) ∧
    write (site 5) atBuffer 4 [] 0 output = some (values [4,0,1]) :=
  ⟨rfl,rfl,rfl⟩

theorem invalidCounts :
    write (site 5) atBuffer 2 [65,195,169] 3 output = none ∧
    write (site 5) atBuffer 1 [65] 2 output = none ∧
    write (site 5) atBuffer 0 [256] 1 output = none ∧
    write (site 5) {atBuffer with allocation := {buffer with mutable := false}}
      0 [65] 1 output = none :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem callback :
    provider none (fun _ => true) (emit 1) (emit 2) (emit 3) = emit 1 ∧
    provider (some (emit 4)) (fun _ => false) (emit 1) (emit 2) (emit 3) =
      .bind (emit 4) (fun _ => emit 3) :=
  ⟨rfl,rfl⟩

def via (a : Value) : Term Nat := values a.bits
theorem allocator :
    let a : Value := ⟨"allocator",[1],[]⟩
    let b : Value := ⟨"allocator",[2],[]⟩
    materialize a (some b) via (fun x vs => values (x.bits ++ vs)) via =
      .ensure (.bind (values [2]) (fun vs => values (2::vs))) (fun _ => values [2]) ∧
    materialize a none via (fun _ _ => skip) via =
      .ensure (.bind (values [1]) (fun _ => skip)) (fun _ => values [1]) :=
  ⟨rfl,rfl⟩

theorem wrongSize (h before) :
    ¬published before h [65] (some buffer) ∧
    ¬owned h [65] none ∧ owned h [] none ∧
    ¬owned h [65,66,67,68] (some {buffer with mutable := false,owner := none}) :=
  ⟨fun bad => by have := (extent bad.1).1; contradiction,
   by simp [owned],rfl,separate (w := buffer) (off := 0) (bs := [65,66,67,68]) rfl _ _⟩

end Production.Standard.General.Formatting.Delivery.Tests
