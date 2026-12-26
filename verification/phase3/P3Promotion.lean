import P3Owners

/- A field introduced by using is a projection of a specific lexical
   cell. Lookup by receiver spelling after another declaration would
   select the wrong record. Copying the initial field would lose writes. -/
namespace Production.Standard.Calls.Promotion
open PartC
set_option autoImplicit false

def within (receiver : Binding) (field : Field) : Field :=
  match receiver.member with
  | none => field
  | some base => {field with offset := base.offset + field.offset}

def member (receiver : Binding) (field : Field) : Binding :=
  ⟨field.ty,receiver.atName,receiver.fixed,.inferred,some (within receiver field),false⟩

def denial (p : Site) : Cause := ⟨"check","names-using",p,[]⟩

-- A using parameter is read-only because it is a value parameter.
-- An immutable receiver local has an additional source reason.
def writes (h : Header) (v : Binding) (p : Site) : List Cause :=
  if !v.fixed then []
  else if v.member.isSome && Owners.parameterSlot h v.atName then
    [denial p]
  else [⟨"check","binding-immutable",p,[v.atName]⟩]

structure Scope where
  check : Check
  names : List String
  seen : List Step := []
  problem : Option Cause := none

def available (s : Scope) (key : String) :=
  (s.check.globals.lookup key).isNone &&
  (s.check.catalogue.names.lookup key).isNone &&
  (s.check.catalogue.constants.lookup key).isNone

-- Detect collisions in this block only. Conflicts do not invent a
-- new receiver for subsequent uses. Siblings never share these names.
def enter (s : Scope) (p useAt : Site) (base : Binding) : Option Scope := do
  let .record shape := base.ty | none
  let fields ← s.check.catalogue.fields shape
  guard (fields.all fun f => available s f.key && Node.id (.mk f.key useAt []))
  let fresh := fields.filter fun f => !s.names.contains f.key
  let inserts := fresh.map (fun f => (f.key,member base f))
  let diagnostic := if fresh.length == fields.length then none else some (denial p)
  return {check := {s.check with locals := inserts ++ s.check.locals}
          names := inserts.map Prod.fst ++ s.names
          seen := s.seen ++ [.openFields useAt base.atName]
          problem := s.problem <|> diagnostic}

def parameters (c : Check) : Option Scope :=
  c.here.params.foldlM (fun s (_,v) =>
    if v.promotes then enter s v.atName v.atName v else some s)
    {check := c, names := c.locals.map Prod.fst}

def statement (c : Check) (names : List String) (p : Site) (args : List Node) : Option Scope := do
  guard (!args.isEmpty)
  let inputs ← (arguments args).mapM fun row => do
    let [x] := row | none
    let receiver ← c.locals.lookup x.text
    return (x.site,receiver)
  inputs.foldlM (fun s (useAt,v) => enter s p useAt v) {check := c,names}

end Production.Standard.Calls.Promotion
