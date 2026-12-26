import P3FinalSignatures

/- Source headers are instances of the declaration's own fields. No
   successful body, emitted specialization, or winning call is needed
   to read the header of a rival. -/
namespace Production.Standard.Final.Signatures
open PartC (Callee Site Value)
open General General.Source General.Spec General.Spec.Calculus
open Source.Sequence.Fold Scopes Written
open ThorFrontParse (Tree)
set_option autoImplicit false

def reader (s : Raw.Universe) (m : Project) (h : SignatureText) :=
  let a := m.basis.names.answers
  Raw.Types.signatureReader s a h.decl.unit (Raw.Types.definitions s a) (Raw.constants s a a)

def entry (name : String) (pos : Site) (x : Raw.Types.Part) : Raw.Types.Bound :=
  ⟨⟨name,pos,.fileOnly,[]⟩,x⟩

def interpreted (r : Raw.Types.Reader) (bs : Raw.Types.Prefix) (t : Tree) :=
  (r.read bs t).map Prod.fst

def evidence (m : Project) (h : SignatureText) (d : Declaration) (j : Nat)
    (env : Lexical Ground) (xs : Raw.Types.Prefix) :=
  let atInputs := points (h.ins.take (j+1))
  let unique := atInputs.eraseDupsBy (fun a b => a.name == b.name)
  xs.length = unique.length ∧
  ∀ z ∈ unique.zip xs,
    let p := z.1
    let id := Raw.site h.decl.unit p.id
    if p.dim then ∃ v c, d.substitution p.name = some v ∧
      Raw.ScalarInput.constant v = some c ∧ z.2 = entry p.name id (.exact c)
    else ∃ ty, nearest env p.name = some ty ∧
      d.original.key.2.lookup ("$" ++ p.name) = some (m.basis.calls.phase.context.tags.token ty) ∧
      z.2 = entry p.name id (.type ty)

def parameter (m : Project) (hUnit : Frontend.Unit) (r : Raw.Types.Reader) (d : Declaration)
    (env : Lexical Ground) (bs : Raw.Types.Prefix) (x : SlotText)
    (f : Linking.Formal Ground) (part : Raw.Types.Part) :=
  let ty := f.param.type
  let token := m.basis.calls.phase.context.tags.token
  let lookup := x.ty.bind (interpreted r bs)
  let init := x.fill.bind (interpreted r bs)
  if x.typePort then ty = .native "typeid" ∧
    ∃ t, nearest env x.name = some t ∧ d.substitution x.name = some (token t) ∧ part = .type t
  else
    (match x.ty,f.param.supplied with
     | some _,_ => lookup.bind Raw.Types.Part.ground = some ty
     | none,some (_,.location) => ty = m.basis.names.locationType
     | none,some _ => ty = .native "string"
     | none,none => (init.bind Raw.Types.Part.known = some ty ∨
         (init.bind Raw.Types.Part.scalar).map Raw.Constant.defaultType = some ty ∨
         ∃ lit, ∃ k : Callee, ∃ head, Raw.Types.inlineLiteral x.field = some lit ∧
           k.1 = Raw.site hUnit lit ∧ headAt m.basis.calls k = some head ∧
           ty = head.signature.key)) ∧
    (if x.erased then
       ∃ v, d.substitution x.name = some v ∧
         ((∃ c, Raw.ScalarInput.constant v = some c ∧ part = .exact c ∧
            Raw.ScalarInput.bind ty c = some v) ∨
          (∃ key h, m.basis.calls.decode v = some key ∧ headAt m.basis.calls key = some h ∧
            ty = h.signature.key ∧ h.pureFn ∧ part = .target (.mk h [] [] none)))
     else match lookup with
       | some (.procedure cb) => part = .target cb
       | _ => part = .value ty)

-- The type of a default is read at the definition, with only earlier
-- positions visible. An omitted result_of sees that callback interface.
def fills (m : Project) (r : Raw.Types.Reader) (h : SignatureText) (d : Declaration)
    (bs : Raw.Types.Prefix) (x : SlotText) (f : Linking.Formal Ground)
    (used : Bool) : Prop :=
  let val := d.defaults.lookup f.binder
  let c := m.basis.calls
  if f.param.supplied.isSome then val = none
  else if x.rest then val = some (m.basis.machine.zero f.param.type)
  else match x.fill with
  | none => val = none
  | some t =>
    if x.typePort then
      if used then val = none
      else ∃ ty, (interpreted r bs t).bind Raw.Types.Part.ground = some ty ∧
        val = some (c.phase.context.tags.token ty)
    else if let some lit := Raw.Types.inlineLiteral x.field then
      if used then val = none
      else ∃ key : Callee, key.1 = Raw.site h.decl.unit lit ∧ val = some (c.addressOf key)
    else
      (∃ v, (interpreted r bs t).bind Raw.Types.Part.scalar = some v ∧
        val.isSome ∧ Raw.ScalarInput.bind f.param.type v = val) ∨
      (∃ v, m.basis.constants (Raw.site h.decl.unit t,d.original.key.2) =
        some (f.param.type,v) ∧ val = some v)

-- The same prefix is used for the proposed header, omitted arguments
-- and constraints. A reference in one parameter cannot see a later one.
def typed (s : Raw.Universe) (m : Project) (h : SignatureText) (d : Declaration)
    (env : Lexical Ground) (occupied : List Nat) (scope : Raw.Types.Prefix) :=
  let r := reader s m h
  let ins := d.original.inputs
  interface h d ∧ (d.defaults.map Prod.fst).Nodup ∧
    (∀ k ∈ d.defaults.map Prod.fst, k ∈ ins.map Linking.Formal.binder) ∧
    ∃ terms : Raw.Types.Prefix, terms.length = ins.length ∧
      (∀ j x f p, h.ins[j]? = some x → ins[j]? = some f → terms[j]? = some p →
        ∃ types, evidence m h d j env types ∧
          let bs := types ++ (terms.take j).filter (·.entry.name != "_")
          p = entry x.name x.pos p.meaning ∧
          parameter m h.decl.unit r d env bs x f p.meaning ∧
          fills m r h d bs x f (occupied.contains j)) ∧
      ∃ allTypes, evidence m h d ins.length env allTypes ∧
        scope = allTypes ++ terms.filter (·.entry.name != "_") ∧
        ∀ z ∈ h.outs.zip d.original.outputs,
          (z.1.ty.bind (interpreted r scope)).bind Raw.Types.Part.ground = some z.2.type

-- A result convention is fixed before substitution. Keep local names
-- visible (they can shadow a package type) but do not supply actual
-- values or types. A predicate has no ground type or scalar projection.
def unresolvedAtDeclaration (r : Raw.Types.Reader) (scope : Raw.Types.Prefix)
    (outs : List SlotText) : List Nat :=
  let openNames := scope.map fun x => {x with meaning := Raw.Types.Part.predicate}
  outs.zipIdx.filterMap fun (slot,i) =>
    let read := (slot.ty.bind (interpreted r openNames)).bind Raw.Types.Part.ground
    if read.isNone then some i else none

def activeHeader (s : Raw.Universe) (m : Project) (d : Procedure) :=
  ∃ v h, ∃ original : Declaration, ∃ types supplied scope,
    atSource s m v ∧ v.enters d ∧ read v = some h ∧ original.runtime = d.header ∧
    typed s m h original types supplied scope ∧
    d.unresolvedResults = unresolvedAtDeclaration (reader s m h) scope h.outs ∧
    Raw.Types.satisfies (reader s m h) scope h.clauses = some true

end Production.Standard.Final.Signatures
