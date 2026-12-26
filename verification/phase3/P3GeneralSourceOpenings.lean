import P3GeneralSourceWhen

namespace Production.Standard.General.Source.Raw.Openings
open PartC (Site)
open Reference.Surface Sequence.Fold
set_option autoImplicit false

-- Keep the lookup in Catalog.scope authoritative. On a failed scope,
-- explain a definite conflict or missing selection at its written token.
-- A partial SDK interface gives positive evidence only.
def atName (i : Catalog.Import) (name : String) : Site :=
  match i.request with
  | .selected _ n ns => i.selected[(n::ns).idxOf name]?.getD i.atUse
  | _ => i.atUse

def inspect (p : Catalog.Project) (a : Catalog.Answers) (own : List Names.Entry) :
    List Catalog.Import → List String → List String → Option Site
  | [], members, _ => (own.find? fun e => members.contains e.name).map (·.site)
  | i::more, members, qualifiers => do
    let world := Catalog.modules p a
    let pair ← Catalog.imported world i
    let (pkg,r) := pair
    if let .selected _ x xs := r then
      let exports := Names.exports pkg
      if let some name := (x::xs).find? (fun n => (exports.lookup n).isNone) then
        let provider ← Opened.unique world (·.contents.identity == i.owner)
        guard provider.exhaustive
        return atName i name
      if let some k := (List.range (xs.length+1)).find? (fun k =>
          (x::xs)[k]?.any ((x::xs).take k).contains) then
        return i.selected[k]?.getD i.atUse
    let frame ← Names.expose pkg r
    -- Keep a spelling used both as a qualifier and an ordinary name
    -- open until precedence for that overlap is specified. Only two
    -- direct members or two qualifiers give a definite import clash.
    let locals := frame.filterMap fun (n,b) =>
      match b with | .original _ => some n | _ => none
    let refs := frame.filterMap fun (n,b) =>
      match b with | .namespaceAt _ => some n | _ => none
    let names := locals ++ Catalog.reserved p pair
    if let some n := names.find? members.contains then return atName i n
    if refs.any qualifiers.contains then return i.atUse
    inspect p a own more (names ++ members) (refs ++ qualifiers)

def scopeFault (s : Universe) : Option Site := do
  let ds ← Question.decisions s
  let a := Question.answers ds
  guard (!ready s.project a)
  s.project.units.findSome? fun u => u.files.findSome? fun f => do
    guard (Catalog.scope s.project a u f).isNone
    inspect s.project a (Catalog.present a f.entries) (Catalog.present a f.imports) [] []

def fault (s : Universe) := Question.conditionalImport s <|> scopeFault s

theorem excludesSuccess {s pos} (found : fault s = some pos) : Question.solve s = none := by
  cases bad : Question.conditionalImport s
  case some =>
    have veto : Question.decisions s = none := by
      unfold Question.decisions
      rw [bad]
      rfl
    simp [Question.solve,veto]
  simp [fault,bad] at found
  unfold scopeFault at found
  obtain ⟨ds,answers,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,stop,_⟩ := Option.bind_eq_some_iff.mp found
  simp [guard] at stop
  simp [Question.solve,answers,guard,stop]

-- No imported member can be displaced by a declaration in a sibling
-- file. Resolution of a local binder is a separate, earlier lookup.
private theorem found {xs : Names.Frame} {n b}
    (unique : (xs.map Prod.fst).Nodup) (member : (n,b) ∈ xs) :
    xs.lookup n = some b := by
  induction xs with
  | nil => contradiction
  | cons hd tl ih =>
    rcases hd with ⟨name,binding⟩
    simp only [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp member with eq | rest
    · cases eq
      simp
    · have different : n ≠ name := by
        intro eq
        subst name
        exact unique.1 (List.mem_map.mpr ⟨_,rest,rfl⟩)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr different,ih unique.2 rest]

theorem fileFrame {p a u f env} (ok : Catalog.scope p a u f = some env) :
    ∃ imports localFrame,
      (Catalog.present a f.imports).mapM (Catalog.imported (Catalog.modules p a)) = some imports ∧
      Names.file (Catalog.frame (Catalog.present a f.entries)) imports = some localFrame ∧
      ∀ n b, (n,b) ∈ localFrame → env.lookup n = some b := by
  unfold Catalog.scope Catalog.scopeWith at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨imports,selected,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨here,defined,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  refine ⟨imports,here,selected,defined,fun n b mem => ?_⟩
  simp [List.lookup_append,found (Names.distinct defined) mem]

end Production.Standard.General.Source.Raw.Openings
