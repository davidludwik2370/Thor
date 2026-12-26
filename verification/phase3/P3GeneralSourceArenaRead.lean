import P3GeneralSourceArenaScope

/- Only an implicit context selector can change the ambient allocator.
   Creation registers the destructor where the call was made. A saved
   allocator is read by binder identity, including during deferred work. -/
namespace Production.Standard.General.Source.Raw.Regional
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold
set_option autoImplicit false

structure Scope where
  env : Lexical
  allocators : List Callee := []

def source (c : Body.Context) (scope : Scope) (t : Tree) : Option Source := do
  let t := Opt.ungroup t
  if ambient t then return .current
  let .inr e ← binding c.src c.answers c.unit t scope.env.frames | none
  let k := (e.site,c.head.key.2)
  guard (scope.allocators.contains k)
  return .localName k

def factory (c : Body.Context) (env : Lexical) (t : Tree) : Option Site := do
  guard ((← Service.memberName c env t .basic) == "scoped_arena")
  let _ ← Service.associate c.unit t []
  return site c.unit t

theorem located {c env t p} (seen : factory c env t = some p) :
    Service.memberName c env t .basic = some "scoped_arena" ∧ p = site c.unit t := by
  simp [factory,guard,bind,Option.bind_eq_some_iff] at seen
  obtain ⟨_,eq,rfl,_,_,rfl⟩ := seen
  exact ⟨eq,rfl⟩

def builtin (c : Body.Context) (bs : Lexical) (t : Tree) (want : String) : Option (List Tree) := do
  guard ((header t).kind == "Call" && ((header t).wire.roles.lookup "ellipsis").isNone)
  let .inl name ← binding c.src c.answers c.unit (← child t "callee") bs.frames | none
  guard (name == want)
  group t "args"

def allocator (c : Body.Context) (ctx : Scope) (arg : Tree) : Option Source := do
  if (header arg).kind != "FieldValue" then return ← source c ctx arg
  let key ← child arg "field"
  guard ((header key).kind == "Ident" && (header key).name == "allocator")
  source c ctx (← child arg "value")

def make (c : Body.Context) (ctx : Scope) (k : Callee) (t : Tree) : Option Code := do
  let bs := ctx.env
  let elem::size::args ← builtin c bs t "make" | none
  guard ((← Slot.localType c.src c.answers c.unit bs.frames bs.value bs.atUse elem) ==
    .slice (.native "int"))
  let n ← Body.expression c bs size
  let count ← (← n.scalar).integer?
  let _ ← Body.place c (site c.unit size) n [(.native "int",.value)]
  let src ← match args with
    | [] => some Source.current
    | [a] => allocator c ctx a
    | _ => none
  return .ints (site c.unit t) k count src

def resetAt (c : Body.Context) (s : Scope) (t : Tree) : Option Code := do
  guard ((header t).kind == "ExpressionStatement")
  let [a] ← builtin c s.env (← child t "expr") "free_all" | none
  return .clear (← allocator c s a)

abbrev Wrap := Code → Code

def assign (c : Body.Context) (ctx : Scope) (t : Tree) : Option (Wrap × List Callee) := do
  let (dst,rhs) ← if (header t).kind == "Assignment" then do
      let [lhs] ← group t "lhs" | none
      guard ((header t).op == "=" && ambient lhs)
      let [arg] ← group t "rhs" | none
      pure (none,arg)
    else do
      guard (variableGroup t && !(details t).promoted && ((header t).wire.roles.lookup "type").isNone)
      let [n] ← localNames c.unit t | none
      guard (n.name != "_" && (← Body.markers c t [n]).isEmpty)
      let [arg] ← group t "values" | none
      pure (some (n.site,c.head.key.2),arg)
  let v := Opt.ungroup rhs
  let next := dst.toList ++ ctx.allocators
  if let some p := factory c ctx.env v then return (Code.acquire p dst,next)
  if let some x := source c ctx v then return (Code.next (.choose dst x),next)
  let some key := dst | none
  return (Code.next (← make c ctx key v),ctx.allocators)

abbrev Reader := Scope → Option Code

structure Results where
  here : Reader
  below : List (Tree × Reader)

def lines (c : Body.Context) (t : Tree) (xs : Parts Results) : Results :=
  let below := xs.flatMap fun e => (e.1,e.2.here)::e.2.below
  let atScope : Reader := fun outer => do
    guard ((header t).kind == "Block")
    let b ← Raw.block c.unit c.head.key.2 t
    let sel ← Local.passes c.src c.answers c.unit outer.env c.head.key.2 b
    let mut ids := outer.allocators
    let mut wrappers : List Wrap := []
    for i in [:b.order.length] do
      let some x := b.order[i]? | none
      if ← Catalog.active sel.checking x.path then
        let (stmt,frame) ← cursor b sel.collecting sel.checking i
        guard (Catalog.visible frame).isSome
        let scope : Scope := ⟨push c.src c.answers c.unit b outer.env frame,ids⟩
        match (header stmt).kind with
        | "When" => pure ()
        | "Declaration" | "Assignment" =>
          let (f,new) ← assign c scope stmt
          wrappers := f::wrappers
          ids := new
        | "Block" =>
          let (_,reader) ← Reference.Surface.Opened.unique below (fun (v,_) =>
            v.span == stmt.span && (header v).kind == "Block")
          wrappers := Code.next (← reader scope)::wrappers
        | "Return" =>
          guard ((← group stmt "values").isEmpty && c.head.outputs.isEmpty)
          wrappers := Code.next .leave::wrappers
        | "Defer" =>
          let cleanup ← resetAt c scope (← child stmt "stmt")
          wrappers := (fun work => .ensure work cleanup)::wrappers
        | _ => wrappers := Code.next (← resetAt c scope stmt)::wrappers
    return .block (wrappers.foldl (fun code f => f code) .done)
  ⟨atScope,below⟩

def program (i : Origins.Prepared) (s : Universe) : Option Code := do
  let a := Question.answers (← Question.solve s)
  let key ← entry i s a
  let d ← declared s a key.1
  let h ← Types.signature s a key.1
  let (_,t) ← d.routine
  let frame ← procedureFrame d.unit d.value
  let c : Body.Context := ⟨s,a,i.command,d.unit,h⟩
  (fold (lines c) t).here ⟨{outermost s a with frames := [frame]},[]⟩

end Production.Standard.General.Source.Raw.Regional
