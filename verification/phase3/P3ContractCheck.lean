import P3ContractCall

/- Walk the actual typed instructions before required or optional host
   work. The bound on recursion is derived from the input syntax. A
   call consumes a summary, not an extra level of source nesting. -/
namespace Production.Standard.Contracts
open PartC Calls
set_option autoImplicit false

def allocate (f : Spec) (s : Frame) (site slot : Site) : Frame :=
  let writable := (f.func.slices.lookup slot).getD [] == []
  s.set slot (.header ⟨[site],true,writable,site,none⟩)

def record (f : Spec) (s : Frame) (slot : Site) (v : Item) : Frame :=
  let actual := match v with
    | .header r => Item.header {r with
        writable := r.writable && (f.func.slices.lookup slot).getD [] == []}
    | _ => v
  s.set slot actual

def simple (f : Spec) (s : Frame) : Step → Check Frame
  | .start _ => return s
  | .push (.flag b) => return s.push (.truth b)
  | .push _ => return s.push .scalar
  | .read p slot => s.read slot p
  | .arrange ps => do return {s with stack := ← obtain? (Calls.Parallel.arrange ps s.stack)}
  | .patch .. | .discard => do
    let v::rest := s.stack | outside
    match v with
    | .scalar | .truth _ => return {s with stack := rest}
    | _ => outside
  | .bind _ slot => do
    let v::rest := s.stack | outside
    return record f {s with stack := rest} slot v
  | .create p slot _ => return allocate f s p slot
  | .free p slot true => return {s with pending := (p,slot)::s.pending}
  | .free p slot false => s.release f p slot
  | .negate => do
    let v::rest := s.stack | outside
    match v with
    | .truth b => return {s with stack := .truth (!b)::rest}
    | .scalar => return s
    | _ => outside
  | .duplicate => do
    let v::_ := s.stack | outside
    match v with
    | .scalar | .truth _ => return s.push v
    | _ => outside
  | .interval _ => do
    let .scalar::.scalar::.scalar::tail := s.stack | outside
    return {s with stack := .scalar::tail}
  | .reduce _ n _ => do
    require (n ≤ s.stack.length && (s.stack.take n).all fun v =>
      match v with | .header _ => false | _ => true)
    return {s with stack := .scalar :: s.stack.drop n}
  | .arithmetic .. => do
    let .scalar::.scalar::tail := s.stack | outside
    return {s with stack := .scalar::tail}
  | .binary op => do
    let b::a::tail := s.stack | outside
    let test := match op,a,b with
      | .eq,.truth l,.truth r => Item.truth (l == r)
      | .ne,.truth l,.truth r => Item.truth (l != r)
      | _,_,_ => Item.scalar
    return {s with stack := test::tail}
  | .gather p op => do
    require (op.arity ≤ s.stack.length)
    let consumed := s.stack.take op.arity
    let tail := s.stack.drop op.arity
    let mut checked := s
    for item in consumed do
      if let .header r := item then
        if let .count _ := op then continue
        checked ← checked.touch r
    let rest := {checked with stack := tail}
    if let .seal _ := op then return rest.push (.header ⟨[p],true,true,p,none⟩)
    return if op.result then rest.push .scalar else rest
  | .series p op => do
    let .header r::tail := s.stack.drop (op.arity - 1) | outside
    let checked ← s.touch r
    let result := if op.allocates then Item.header ⟨[p],true,true,p,none⟩ else Item.scalar
    return {checked with stack := result::tail}
  | .measure => do
    let .header _::tail := s.stack | outside
    return {s with stack := .scalar::tail}
  | .pick p form _ => do
    let .header r::tail := s.stack.drop form.arity | outside
    let after ← s.touch r
    let next := {after with stack := tail}
    match form with
    | .item => return next.push (.header {r with use := p})
    | .range .. => next.derive r p
  | .view p => do
    let .header r::tail := s.stack | outside
    Frame.derive {s with stack := tail} r p
  | .load _ => do
    let .header r::tail := s.stack | outside
    let after ← s.touch r
    return {after with stack := .scalar::tail}
  | .store p => do
    let _::.header r::tail := s.stack | outside
    let after ← s.touch r
    mayWrite f r p
    return {after with stack := tail}
  | .showInt _ => do
    let _::tail := s.stack | outside
    return {s with stack := tail}
  | .construct _ fields => do
    require (fields.length ≤ s.stack.length)
    return {s with stack := .scalar::s.stack.drop fields.length}
  | .project _ | .finishSwitch _ | .openFields .. => return s
  | .leave p => close f s p
  | _ => outside

def arm (test : Item) (value : Bool) : Bool :=
  match test with
  | .truth flag => flag == value
  | _ => true

def endScope (f : Spec) (s : Frame) (next : Frame) : Check Frame :=
  if next.closed then pure next else next.unwind f s.pending

def stable (entry last : Frame) :=
  entry.stack == last.stack && entry.debts == last.debts && entry.ended == last.ended &&
    entry.pending == last.pending && entry.loans == last.loans && entry.expired == last.expired &&
    entry.cells.all (fun (slot,v) => last.cells.lookup slot == some v)

-- Indirect pure calls borrow all slice actuals. The callback cannot
-- consume a loan or return a borrowed value. As for direct calls, touch
-- the evaluated references again after the last argument has run.
def callback (s : Frame) (site : Site) (a : Arrow) : Check Frame := do
  let n := a.inputs.length
  let .scalar::tail := s.stack.drop n | outside
  let saved := (s.stack.take n).reverse
  let done ← (a.inputs.zip saved).foldlM (fun prior (ty,v) => do
    match ty,v with
    | .slice,.header r =>
      require a.pureFn
      prior.touch r
    | .int,.scalar | .bool,.scalar | .bool,.truth _ => return prior
    | _,_ => outside) {s with stack := tail}
  match a.result with
  | none => return done
  | some .slice =>
    require a.pureFn
    return done.push (owner site)
  | _ => return done.push .scalar

def walk (env : Table) (f : Spec) : Nat → List Step → Frame → Check (List Frame)
  | 0,_,_ => outside
  | n+1,xs,start => xs.foldlM (fun states step => do
    let successors ← states.mapM fun s => do
      if s.closed then return [s]
      match step with
      | .indirect p a _ => return [← callback s p a]
      | .call p k arity => invoke env f p k arity s
      | .generic p k ts => invoke env f p (instanceKey k ts) ts.length s
      | .candidate _ _ _ _ inner | .retained _ inner => walk env f n inner s
      | .branch p yes no =>
        let test::tail := s.stack | outside
        let entry := {s with stack := tail}
        let select := fun flag => if f.guarded then
          {entry with choices := (p,flag)::s.choices} else entry
        let a ← if arm test true then walk env f n yes (select true) else pure []
        let b ← if arm test false then walk env f n no (select false) else pure []
        (a ++ b).mapM (endScope f entry)
      | .short skip inner =>
        let test::tail := s.stack | outside
        let a ← if arm test (!skip) then walk env f n inner {s with stack := tail} else pure []
        let b := if arm test skip then [{s with stack := .truth skip::tail}] else []
        return a ++ b
      | .loop _ test body =>
        let guards ← walk env f n test s
        require (!guards.isEmpty && guards.all fun q =>
          q.stack.length == s.stack.length + 1 && stable s {q with stack := q.stack.drop 1})
        let exits ← (← walk env f n body s).mapM (endScope f s)
        require (!exits.isEmpty && exits.all (fun last => last.closed || stable s last))
        return s :: exits.filter (·.closed)
      | _ => return [← simple f s step]
    return successors.flatten.eraseDups) [start]

def yieldsFlag (s : Frame) (flag : Bool) :=
  match s.stack with
  | [.truth b] => flag == b
  | [.scalar] => true
  | _ => false

-- If one boolean has incompatible effects on two exits, report the
-- branch distinguishing those paths. Otherwise the declaration asks
-- for the wrong effect on that boolean, so report the attribute.
def disagreement (d : Demand) (paths : List Frame) : Option Site :=
  paths.findSome? fun left => paths.findSome? fun right => do
    guard ([false,true].any fun b => yieldsFlag left b && yieldsFlag right b &&
      honors d b left != honors d b right)
    let (p,_) ← left.choices.find? fun (p,flag) => right.choices.contains (p,!flag)
    return p

def broken (paths : List Frame) (d : Demand) :=
  d.clause.test.isSome && paths.any (fun s =>
    [false,true].any (fun b => yieldsFlag s b && !honors d b s))

def guards (f : Spec) (paths : List Frame) : Check Unit :=
  if !f.guarded then pure ()
  else if !(paths.all fun s => s.closed && (yieldsFlag s true || yieldsFlag s false)) then outside
  else match f.inputs.find? (broken paths) with
    | none => pure ()
    | some d => reject ((disagreement d paths).getD f.attributeAt) [] "contract-guard"

def verify (env : Table) (f : Spec) : Check Unit := do
  if f.func.head.pureFn then return ()
  let states ← walk env f f.func.head.weight f.func.code (initial f)
  require (!states.isEmpty)
  let paths ← states.mapM fun s => if s.closed then pure s else close f s f.block
  guards f paths

-- No new paths are accepted by partially interpreting a contract. A
-- body rejected in the represented fragment produces a source cause,
-- even when no reachable call names that procedure.
def checked (pages : List Packages.Page) (fs : Package) : Option Package := do
  if !pages.any (fun p => p.declarations.any fun x => x.2.clauses.isSome) then return fs
  let env ← bind pages fs
  guard (fs.all fun (_,f) => f.errors.isEmpty)
  let result ← env.mapM fun (k,f) => do
    match verify env f with
    | .ok _ => some (k,f.func)
    | .error none => none
    | .error (some cause) => some (k,{f.func with errors := [cause]})
  guard ((result.flatMap (fun pair => pair.2.errors)).length ≤ 1)
  return result

end Production.Standard.Contracts
