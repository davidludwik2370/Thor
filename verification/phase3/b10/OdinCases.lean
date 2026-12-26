import TargetOdin

namespace Production.Standard.Final.Binding.Odin.Cases
open General General.Source General.Spec General.Spec.Calculus General.Source.Sequence.Fold
open Boundary Boundary.OdinOps
open PartC (Value Site Callee)
set_option autoImplicit false

private def symbol (name : String) : Site := ("thor:basic/" ++ name,0,0)
private def lib (name : String) (pkg := "thor:basic") (atDecl : Option Site := none) : Origin.Native :=
  .installed "thor:basic" (pkg,0,0) ⟨name,atDecl.getD (symbol name),.external,[]⟩
private def key (name : String) : Callee := (symbol name,[])
private def syntaxAt (k : Callee) : Catalogue := fun _ =>
  some (.retained (.atUse ⟨k.1,.thor,.extension "basic-pmap",[k],[]⟩ [] [] []))

#guard (service (syntaxAt (key "pmap")) (lib "pmap") (key "pmap")).any fun
  | .parallel => true
  | _ => false
#guard (service (syntaxAt (key "pmap")) (lib "pmap" "other") (key "pmap")).isNone
#guard (service (syntaxAt (key "pmap")) (lib "pmap" "thor:basic" (some (symbol "zip"))) (key "pmap")).isNone
#guard (service (syntaxAt (key "zip")) (lib "pmap") (key "zip")).isNone
#guard (service (syntaxAt (key "zip")) (lib "pmap") (key "pmap")).isNone
#guard (service (syntaxAt (key "pmap")) (.builtin "pmap") (key "pmap")).isNone
#guard (service (fun _ => none) (lib "pmap") (key "pmap")).isNone
#guard (sort (syntaxAt (key "sorted")) (lib "sorted") (key "sorted")).isNone

example (a : StorageOps) (tok : Value) (ty : Ground) (v : Value) (plain : v.references = []) :
    publishOne a tok ty v = Control.values [v] := by simp [publishOne,plain]
example (a : StorageOps) (tok v : Value) (ty : Ground) :
    publish a [ty,ty] tok [v] = Choice.bad := rfl
example (a : StorageOps) (tok v : Value) (ty : Ground) :
    publish a [ty,ty] tok [v,v] =
      Control.ordered [publishOne a tok ty v,publishOne a tok ty v] := rfl
example (a : StorageOps) (tok : Value) :
    (memory a).close tok = Control.sequence (a.endRegion tok) Control.skip := rfl

example (p : Primitives) (j : Job) (ops : Operations)
    (missing : p.elaborate j ops = .fail) : check p j ops = .fail := by
  rw [check,missing]; rfl
example (p : Primitives) (j : Job) (ops : Operations)
    (reject : p.elaborate j ops = .done none) : check p j ops = .done none := by
  rw [check,reject]; rfl
example (p : Primitives) (j : Job) (ops : Operations) (u : p.Unit)
    (accepted : p.elaborate j ops = .done (some u)) :
    check p j ops = .done (some ⟨j,u⟩) := by rw [check,accepted]; rfl
example (p : Primitives) (j : Job) (u : p.Unit) :
    produce p j ⟨j,u⟩ = p.link j u := by simp [produce]
example (p : Primitives) (j j' : Job) (u : p.Unit) (wrong : j ≠ j') :
    produce p j ⟨j',u⟩ = .fail := by simp [produce,wrong]
example (p : Primitives) (j : Job) (a b : Program) (out : Contracts.Output) :
    respond p j (.accepted a out) = respond p j (.accepted b out) := rfl

-- An adaptive read failure remains distinguishable from a type error.
example (p : Primitives) (j : Job) (ops : Operations) (u : p.Unit) (disk : ThorShipReads.World)
    (pass : ThorShipReads.run disk (p.elaborate j ops) = some (some u)) :
    ThorShipReads.run disk (check p j ops) = some (some ⟨j,u⟩) := by
  rw [check,ThorShipReads.chain, pass]
  rfl

end Production.Standard.Final.Binding.Odin.Cases
