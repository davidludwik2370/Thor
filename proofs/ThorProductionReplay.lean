import ThorProductionBytes

namespace ThorProduction
open ThorExtension ThorTyped

-- Declaration 0 is the entry. A poly instance is the specialization at
-- machine int. Binding, formal and capture identities use disjoint spaces.
def dataKey : Key := ⟨1,0,0⟩
def aliasKey : Key := ⟨1,1,0⟩
def temp (p : Site) : Key := ⟨2,p.first,0⟩
def key (i : Nat) (d : Unary) : Key := ⟨0,i+1,d.poly.toNat⟩
def formal (i : Nat) : Key := ⟨3,i+1,0⟩

def Unary.declaration (d : Unary) (i : Nat) : Decl :=
  let t := if d.poly then ThorIdentity.TypeTerm.variable "T" else word {}
  let subst := if d.poly then [("T",word {})] else []
  let sig : ThorDispatch.Instance :=
    ⟨⟨d.name,[⟨d.param,t,none,false⟩],t⟩,subst,[],[],false⟩
  let x := Source.Expr.use (formal i)
  ⟨key i d,formal i,sig,.returnVal (if d.neg then .neg x else x)⟩

def Unary.code (d : Unary) (i : Nat) : Flow.Instr :=
  .snapshot (if d.neg then .minus (.slot (formal i)) else .slot (formal i))

def Unary.region (d : Unary) (i : Nat) : Pair :=
  let api : Interface := ⟨key i d,[⟨formal i,.int,⟨8,8⟩,none⟩],[],.int,⟨8,8⟩,{}⟩
  ⟨⟨api,.thor (.core (d.declaration i).body)⟩,⟨api,d.code i⟩⟩

-- Source dispatch selects by declaration, including losing candidates at
-- a callback. Target lookup follows the copied binding in Odin source order.
def Shape.table (s : Shape) := s.defs.zipIdx.map fun (d,i) => d.declaration i

def Shape.invoke (s : Shape) (p : Site) (n : String) (x : Source.Expr) (b : Surface) :=
  match s.alias with
  | some (a,name) =>
    if n == a then
      let target := (s.table.find? (fun (d : Decl) => d.signature.template.identity == name)).map Decl.key
      Surface.invoke p (.callback target aliasKey) s.table x (temp p) b
    else .invoke p .overload (s.table.filter fun (d : Decl) => d.signature.template.identity == n) x (temp p) b
  | none => .invoke p .overload (s.table.filter fun (d : Decl) => d.signature.template.identity == n) x (temp p) b

def Shape.call (s : Shape) (p : Site) (n : String) (x : Odin.Term) (b : Flow.Instr) : Flow.Instr :=
  let name := s.resolveName n
  match s.defs.zipIdx.find? (fun (d,_) => d.name == name) with
  | none => .nop
  | some (d,i) => .invoke p (key i d) [x] [formal i] (d.code i) (temp p) b

def Shape.ownerAt (s : Shape) : Site :=
  ⟨0,s.heading.utf8ByteSize+4,s.heading.utf8ByteSize+s.binding.utf8ByteSize-1⟩
def Shape.resultAt (s : Shape) : Site :=
  ⟨0,s.beforeReturn.utf8ByteSize+11,s.readAt.last+1⟩
def Shape.exit (s : Shape) : Surface :=
  s.invoke s.resultAt s.result (.index s.readAt false (.use dataKey) (.integer s.position))
    (.tail (.use (temp s.resultAt)))

def Shape.snapshot (s : Shape) : Flow.Instr :=
  s.call s.resultAt s.result (.subscript s.readAt true true false (.slot dataKey) (.word s.position))
    (.snapshot (.slot (temp s.resultAt)))

def Store.site (w : Store) (s : Shape) (offset : Nat) : Site :=
  ⟨0,offset+4,offset+(w.row s).utf8ByteSize-1⟩
def Store.invokeAt (w : Store) (s : Shape) (offset : Nat) : Site :=
  let i := (w.site s offset).last
  ⟨0,i-w.call.utf8ByteSize,i⟩

-- A forced call must be a closed word specialization. Evaluate the selected
-- source body, independently of the printer's lookup and emitted literal.
def Store.evaluate (w : Store) (s : Shape) : Option Int := do
  let ds := s.table.filter (fun (d : Decl) => d.signature.template.identity == w.callee)
  let d ← resolve {} .overload ds
  match d.body with
  | .returnVal (.use k) => guard (k = d.param); return w.value
  | .returnVal (.neg (.use k)) => guard (k = d.param); return -(w.value : Int)
  | _ => none

def Store.selected (w : Store) (s : Shape) :=
  let req : ThorSemantics.Request :=
    ⟨.normal,if w.fold then .explicitRun else .optional,false,true,false,false⟩
  if w.fold then byDemand req == .execute && w.evaluate s == some (w.folded s)
  else byDemand req == .runtime

def updates (s : Shape) : List Store → Nat → Surface
  | [],_ => s.exit
  | w :: ws,i =>
    let place := Source.Expr.index ⟨0,i+4,i+4+(w.place s).utf8ByteSize⟩ true (.use dataKey) (.integer w.index)
    let p := w.invokeAt s i
    let rest := updates s ws (i+(w.row s).utf8ByteSize)
    let save := fun x => Surface.sequence (.core (.assign (w.site s i) [place] [x])) rest
    if w.fold then save (.integer ((w.evaluate s).getD 0))
    else s.invoke p w.callee (.integer w.value) (save (.use (temp p)))

def writes (s : Shape) : List Store → Nat → Flow.Instr
  | [],_ => s.snapshot
  | w :: ws,i =>
    let cell := Odin.Term.subscript ⟨0,i+4,i+4+(w.place s).utf8ByteSize⟩ true true true
      (.slot dataKey) (.word w.index)
    let next := writes s ws (i+(w.row s).utf8ByteSize)
    let p := w.invokeAt s i
    let value := if w.fold then Odin.Term.word (w.folded s) else .slot (temp p)
    let copy := Flow.Instr.block (.batch (w.site s i) [cell] [value]) next
    if w.fold then copy else s.call p w.callee (.word w.value) copy

def Shape.program (s : Shape) : Surface :=
  let body := updates s s.stores s.beginStores.utf8ByteSize
  let gated := match s.alias with
    | none => body
    | some _ =>
      let start := s.heading.utf8ByteSize+s.binding.utf8ByteSize+4
      .require ⟨0,start,s.beginStores.utf8ByteSize-1⟩ (.immutable aliasKey (s.stores.map fun _ => dataKey)) body
  .withOwner s.ownerAt 0 (.transform .identity (List.replicate s.size 0))
    (.borrow s.ownerAt 0 dataKey true gated)

def Shape.instructions (s : Shape) : Flow.Instr :=
  let p := s.ownerAt
  let ops := writes s s.stores s.beginStores.utf8ByteSize
  .block (.mutate p (.create 0 (List.replicate s.size 0)))
    (.protect p (.pin p 0 dataKey true ops) (.mutate p (.release 0 true)))

def api : Interface := ⟨⟨0,0,0⟩,[],[],.int,⟨8,8⟩,⟨true,true,true⟩⟩
def Shape.entryPair (s : Shape) : Pair :=
  ⟨⟨api,.thor s.program⟩,⟨api,s.instructions⟩⟩

def plan (s : Shape) (o : Origin) : Plan Image :=
  ⟨{},s.image o,s.entryPair :: s.defs.zipIdx.map (fun (d,i) => d.region i),
    (o.ok && o.fresh s.source) && s.good && s.stores.all (·.selected s)⟩

theorem sound (s : Shape) (o : Origin) (a : Image) (ok : replay (plan s o) a = .verified) :
    o.ok ∧ o.fresh s.source ∧ s.good ∧ (∀ w ∈ s.stores, w.selected s) ∧
    a.thor = s.source ∧ a.odin = s.body o ++ s.imports o ∧
    a.nativeIn = s.driver ∧ a.nativeOut = a.nativeIn ∧ a.steps = s.ledger o ∧
    a.expanded = s.expanded o ∧ a.regions = s.regions o ∧
    (∀ r ∈ (plan s o).regions, accepted {} r.src ∧
      ThorBoundary.Refines meaning Flow.odin {} r.src r.dst) := by
  have ev := (exactReplay ..).mp ok
  have good := ev.supported
  simp only [plan,Bool.and_eq_true,List.all_eq_true] at good
  refine ⟨good.1.1.1,good.1.1.2,good.1.2,good.2,?_,?_,?_,?_,?_,?_,?_,fun r m => (ev.each r m).2⟩
  all_goals rw [← ev.complete]; rfl

theorem gates (s : Shape) (o : Origin) (a : Image) (ok : replay (plan s o) a = .verified) :
    ∀ g ∈ active s.program, Allows {} g.2 := by
  have ev := (exactReplay ..).mp ok
  have h := (ev.each s.entryPair (by simp [plan])).2.1
  change ((expand {} s.program).any _) = true at h
  cases ex : expand {} s.program with
  | none => simp [ex] at h
  | some b =>
    have all := checked {} s.program (by simp [ex])
    exact fun _ m => (decision ..).mp (List.all_eq_true.mp all _ m)

end ThorProduction
