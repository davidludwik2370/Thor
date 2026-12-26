import HostRust
import P3Requests

namespace Production.Standard.Final.Binding.Cases
open Boundary Boundary.Contracts Provision PartC
set_option autoImplicit false

private def caps : Capabilities := ⟨[("core","/sdk")],fun _ => False,fun _ => True⟩
private def tools : Manifest := fun _ name bytes =>
  if name == "odin" && bytes == [17] then some caps else none
private def lookup (files : Tree) :=
  (inventory tools {kit RequestTests.host with tools := files} "odin").map (·.image)
#guard lookup [("odin",[17])] == some [17]
#guard lookup [("odin",[18])] == none
#guard lookup [("odin",[17]),("odin",[17])] == none
#guard lookup [("other",[17])] == none
#guard (inventory (fun _ _ _ => some caps)
  {kit RequestTests.host with tools := [("odin",[])]} "odin").isNone

-- Neither a successful application exit nor private state is a Cargo result.
example (p : Rust.Primitives) (k : Kit) (u : Crate) (b : p.Body) (q : p.Registers) :
    Rust.product p ⟨k,.binary u,b⟩ q = none ∧
    Rust.startState p ⟨k,.binary u,b⟩ .script = none := ⟨rfl,rfl⟩
example (p : Rust.Primitives) (k : Kit) (w : Deployment.Workspace) (b : p.Body)
    (q r : p.Registers) (same : p.snapshot q = p.snapshot r) (fs a x) :
    Rust.product p ⟨k,.script w,b⟩ q = Rust.product p ⟨k,.script w,b⟩ r ∧
    Rust.startState p ⟨k,.script w,b⟩ (.application fs a x) = none := by
  exact ⟨congrArg (p.cargo k w) same,rfl⟩

example (p : Rust.Primitives) (k : Kit) (w : Deployment.Workspace)
    (reject : p.typecheck k (.script w) = none) :
    RustOps.prepare (Rust.language p) k w = none := by
  simp [RustOps.prepare, Rust.language, Rust.elaborate, reject]

example (p : Rust.Primitives) (k : Kit) (u : Crate)
    (reject : p.typecheck k (.binary u) = none) :
    RustOps.accepted (Rust.language p) k u = none := by
  simp [RustOps.accepted, Rust.language, Rust.elaborate, reject]

-- The nonterminal channel cannot hide a second exit or a fault.
example (q : Nat) : Rust.decode (.perform (.exit 0) q) = .undefined ∧
    Rust.decode (.perform (.fault "abort") q) = .undefined ∧
    Rust.decode (.perform (.write "dir" "file") q) = .next (some (.write "dir" "file")) q :=
  ⟨rfl,rfl,rfl⟩

example (p : Rust.Primitives) (x : Rust.Typed p) (q : p.Registers)
    (bad : p.instruction x.body q .undefined) :
    ¬ (Rust.machine p x).Defined q := by
  intro h
  have impossible : false = true := (h q .initial).2 .undefined ⟨.undefined,bad,rfl⟩
  contradiction

end Production.Standard.Final.Binding.Cases
