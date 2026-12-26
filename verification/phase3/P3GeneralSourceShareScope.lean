import P3GeneralSourceShareInvoke

/- Source clients use the ordinary lexical passes. A plan carries the
   original expression, including the location selected at each use.
   Deferring a statement delays its reads as well as its writes. -/
namespace Production.Standard.General.Source.Raw.Sharing
open PartC (Callee)
open ThorFrontParse (Tree)
open Sequence.Fold
set_option autoImplicit false

inductive Code (c : Body.Context) where
  | done
  | effect (e : Expr c) (dst : Option Callee)
  | leave
  | branch (test : Expr c) (yes no : Code c)
  | next (a b : Code c)
  | ensure (inside cleanup : Code c)

variable {c : Body.Context}

-- True means an early return. Only structured exits run pending
-- defers. The residual local table records the last writes by site.
def run (io : Support) (ev : Evaluate c) : Code c → Action Bool
  | .done => pure false
  | .leave => pure true
  | .effect e dst => do
    let y ← evaluate io ev e
    if let some k := dst then
      let v ← require y
      modify fun s => s.assign k v
    return false
  | .branch test yes no => do
    let some (.ordinary (.data (.flag b))) ← evaluate io ev test | return ← missing
    if b then run io ev yes else run io ev no
  | .next a b => do
    if ← run io ev a then return true
    run io ev b
  | .ensure body cleanup => do
    let quit ← run io ev body
    if ← run io ev cleanup then return ← missing
    return quit

structure Scope where
  live : Lexical
  vars : Locals := []

def introLocal (c : Body.Context) (outer : Scope) (bs : Lexical) (t : Tree) :
    Option (Code c × Scope) := do
  guard (variableGroup t && !(details t).promoted)
  let [n] ← localNames c.unit t | none
  guard ((← Body.markers c t [n]).isEmpty)
  let [rhs] ← group t "values" | none
  let e ← read c bs outer.vars rhs
  let some ty := e.output | none
  if ((header t).wire.roles.lookup "type").isSome then
    guard (ty == .value (← Body.ascribed c bs t))
  if n.name == "_" then return (.effect e none,outer)
  let key := (n.site,c.head.key.2)
  let fields := match ty with
    | .value g => (key,g)::outer.live.types
    | _ => outer.live.types
  let writable := if (details t).edits.any (·.2.2 == "=") then outer.live.writable
    else key :: outer.live.writable
  return (.effect e (some key),⟨{outer.live with types := fields,writable},(key,ty)::outer.vars⟩)

def simple (c : Body.Context) (ctx : Scope) (t : Tree) : Option (Code c) := do
  match (header t).kind with
  | "ExpressionStatement" =>
    let x ← child t "expr"
    guard ((header x).kind == "Call")
    return .effect (← read c ctx.live ctx.vars x) none
  | "Assignment" =>
    guard ((header t).op == "=")
    let [lhs] ← group t "lhs" | none
    let [rhs] ← group t "rhs" | none
    let e ← read c ctx.live ctx.vars rhs
    let some ty := e.output | none
    if Opt.plainBlank lhs then return .effect e none
    guard ((header lhs).kind == "Ident")
    let k ← useLocal c ctx.live ctx.vars lhs
    guard (ctx.live.writable.contains k && ctx.vars.lookup k == some ty)
    return .effect e (some k)
  | _ => none

abbrev Reader (c : Body.Context) := Scope → Option (Code c)

structure Readers (c : Body.Context) where
  applyAt : Reader c
  below : List (Tree × Reader c)

def blockAt (c : Body.Context) (body : Tree) (rs : List (Tree × Reader c)) (outer : Scope) :
    Option (Code c) := do
  let b ← Raw.block c.unit c.head.key.2 body
  let sel ← Local.passes c.src c.answers c.unit outer.live c.head.key.2 b
  let mut code : List (Bool × Code c) := []
  let mut live := outer
  for i in [:b.order.length] do
    let some x := b.order[i]? | none
    if ← Catalog.active sel.checking x.path then
      let (t,frame) ← cursor b sel.collecting sel.checking i
      guard (Catalog.visible frame).isSome
      let bs := push c.src c.answers c.unit b live.live frame
      match (header t).kind with
      | "When" => pure ()
      | "Declaration" =>
        let (e,after) ← introLocal c live bs t
        live := after
        code := (false,e)::code
      | "Defer" =>
        let cleanup ← simple c ⟨{bs with deferred := true},live.vars⟩ (← child t "stmt")
        code := (true,cleanup)::code
      | _ =>
        let (_,lower) ← Reference.Surface.Opened.unique rs (fun (a,_) =>
          a.span == t.span && (header a).kind == (header t).kind)
        code := (false,← lower ⟨bs,live.vars⟩)::code
  return code.foldl (fun tail (later,e) =>
    if later then .ensure tail e else .next e tail) .done

def lines (c : Body.Context) (t : Tree) (xs : Parts (Readers c)) : Readers c :=
  let below := xs.flatMap (fun e => (e.1,e.2.applyAt) :: e.2.below)
  let atChild := fun key ctx => do
    let i ← (header t).wire.roles.lookup key
    let e ← part xs i
    e.applyAt ctx
  let check : Reader c := fun ctx => do
    match (header t).kind with
    | "Block" => blockAt c t below ctx
    | "If" =>
      guard (((header t).wire.roles.lookup "init").isNone)
      let e ← read c ctx.live ctx.vars (← child t "cond")
      guard (e.output == some (.value (.native "bool")))
      let yes ← atChild "body" ctx
      let no ← if ((header t).wire.roles.lookup "else").isSome then atChild "else" ctx else pure .done
      return .branch e yes no
    | "Return" =>
      guard ((← group t "values").isEmpty && c.head.outputs.isEmpty)
      return .leave
    | _ => simple c ctx t
  ⟨check,below⟩

def program (i : Origins.Prepared) (s : Universe) : Option (Σ c : Body.Context, Code c) := do
  let a := Question.answers (← Question.solve s)
  let key ← entry i s a
  let d ← declared s a key.1
  let h ← Types.signature s a key.1
  let (_,t) ← d.routine
  let frame ← procedureFrame d.unit d.value
  let ctx := {outermost s a with frames := [frame]}
  let c : Body.Context := ⟨s,a,i.command,d.unit,h⟩
  return ⟨c,← (fold (lines c) t).applyAt ⟨ctx,[]⟩⟩

end Production.Standard.General.Source.Raw.Sharing
