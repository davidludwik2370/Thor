import ThorAssignments

/- Resolved statements over the cumulative expression language. Check
   source operand shapes, recover them independently from target code and
   relate the observable worlds even if a computation never returns. -/
namespace ThorPlaceComposition
open ThorExpressions ThorAssignments ThorPlaceMemory
open ThorCompositionPilot (World)
open ThorFrontInfer (Ty)
open ThorTyped (Config Site)
open ThorExpressionLink (shape derived)
open ThorPlaceOps (ptr addPlaces Term)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {E F I J : Type} {a : Engine World I} {b : Engine World J} {f : I → J}

-- Contextual conversion still checks *values* before committing. The
-- static part never grants a permission to write a read-only location.
def compatible (word : Word) (dst src : Ty) : Bool :=
  dst == src || (src == .atom "string" true && dst == .atom "string" false) ||
    (src == ThorLocalTyping.intLiteral &&
      ((ThorScalarOps.width word dst).isSome || (ThorScalarOps.format dst).isSome))

def place (read : E → Option Shape) (d : Destination E) :=
  match d.address with
  | none => d.slot.1.1 == "_"
  | some e => d.slot.1.1 != "_" && read e == some [ptr d.slot.2]

def check (read : E → Option Shape) (word : Word) (s : Assignment E) : Bool :=
  match read s.rhs with
  | none => false
  | some ts =>
    !s.dst.isEmpty && s.dst.length == ts.length && s.dst.all (place read) &&
      (s.dst.zip ts).all (fun (d,t) => compatible word d.slot.2 t)

theorem places (h : Link a b f) (d : Destination (Source I))
    (ok : place (shape a.signatureOf) d = true) :
    place (inspect b.signatureOf) (mapDest (lower f) d) = true := by
  cases addr : d.address with
  | none => simpa [place,mapDest,addr] using ok
  | some e =>
    simp [place,addr] at ok
    simp [place,mapDest,addr,ok.1,inspected h (derived ok.2)]

theorem slots (word) (g : E → F) (ds : List (Destination E)) (ts : Shape) :
    ((ds.map (mapDest g)).zip ts).all (fun (d,t) => compatible word d.slot.2 t) =
      (ds.zip ts).all (fun (d,t) => compatible word d.slot.2 t) := by
  induction ds generalizing ts with
  | nil => rfl
  | cons d ds ih => cases ts <;> simp only [List.map_cons,List.zip_cons_cons,List.all_cons,ih] <;> rfl

theorem checkedTarget (h : Link a b f) {word s}
    (ok : check (shape a.signatureOf) word s = true) :
    check (inspect b.signatureOf) word (emit (lower f) s) = true := by
  cases r : shape a.signatureOf s.rhs with
  | none => simp [check,r] at ok
  | some ts =>
    simp only [check,r,Bool.and_eq_true] at ok
    simp only [check,emit,inspected h (derived r),List.length_map,List.isEmpty_map,slots,
      Bool.and_eq_true]
    refine ⟨⟨ok.1.1,?_⟩,ok.2⟩
    rw [List.all_eq_true]
    intro d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    exact places h p (List.all_eq_true.mp ok.1.2 p hp)

theorem arity (h : Link a b f) (sig : Signal World) {word s}
    (ok : check (shape a.signatureOf) word s = true) {w u xs}
    (out : execute b sig (lower f s.rhs) w = .ok u xs) :
    xs.length = s.dst.length := by
  cases r : shape a.signatureOf s.rhs with
  | none => simp [check,r] at ok
  | some ts =>
    simp only [check,r,Bool.and_eq_true,beq_iff_eq] at ok
    rw [preserved h] at out
    simpa [ok.1.1.2] using congrArg List.length (conforms h sig (derived r) w u xs out)

-- Compound assignments capture the address once, evaluate the right
-- operand, then read the cell from the resulting world. A right operand
-- can change that cell, or even invalidate the captured generation.
def update (native : Bool) (word : Word) (lib : ThorValues.MathPow)
    (op : ThorExpressionOps.Op) (d : Saved) (xs : Pack) (w : World) : Outcome :=
  match d.target,xs,(ThorExpressionOps.signatureOf op) with
  | some addr,[rhs],⟨[t,k],[out]⟩ =>
    if t != d.slot.2 || out != t then fault d.site .malformed w
    else if current w addr then
      match ThorExpressionSlots.convert native word k rhs with
      | none => fault d.site .malformed w
      | some x =>
        next ((ThorExpressionOps.engine World native word lib).run op [⟨t,load w addr⟩,x] w)
          fun u ys => match ys with
            | [v] => store native d v u
            | _ => fault d.site .malformed u
    else fault d.site .undefinedAccess w
  | _,_,_ => fault d.site .malformed w

theorem updateSame (word lib op d xs w) :
    update true word lib op d xs w = update false word lib op d xs w := by
  have h : ∀ args u, (ThorExpressionOps.engine World true word lib).run op args u =
      (ThorExpressionOps.engine World false word lib).run op args u :=
    (ThorExpressionOps.linked World word lib).agrees op
  simp only [update,ThorExpressionSlots.agreement,h,storeSame]

def compound (ev : E → World → Outcome) (word : Word) (lib : ThorValues.MathPow)
    (op : ThorExpressionOps.Op) (d : Destination E) (rhs : E) (w : World) : Outcome :=
  match collect ev [d] w with
  | .ok u [dest] => next (ev rhs u) fun v xs => update false word lib op dest xs v
  | .ok u _ => fault d.site .malformed u
  | .leave k u => .leave k u
  | .diverge u => .diverge u

def modify (run : E → World → Outcome) (word : Word) (lib : ThorValues.MathPow)
    (op : ThorExpressionOps.Op) (d : Destination E) (rhs : E) (w : World) : Outcome :=
  match save run [d] w [] with
  | .ok u [dest] =>
    match run rhs u with
    | .ok v xs => update true word lib op dest xs v
    | .leave k v => .leave k v
    | .diverge v => .diverge v
  | .ok u _ => fault d.site .malformed u
  | .leave k u => .leave k u
  | .diverge u => .diverge u

theorem compoundOrder (h : Link a b f) (sig word lib op d rhs w) :
    modify (execute b sig) word lib op (mapDest (lower f) d) (lower f rhs) w =
      compound (evaluate a sig) word lib op d rhs w := by
  have first := order (preserved h sig) [d] w
  simp only [List.map_cons,List.map_nil] at first
  unfold modify compound
  rw [first]
  cases collect (evaluate a sig) [d] w with
  | leave | diverge => rfl
  | ok u ds =>
    match ds with
    | [] | _::_::_ => rfl
    | [dest] =>
      simp only [preserved h,updateSame]
      cases evaluate a sig rhs u <;> rfl

theorem overlap {w a x d y}
    (p : permitted w a x = true) (q : permitted w d y = true) (r i : Nat) :
    (cells (put true (put true w a x) d y) r)[i]? =
      if r = d.root ∧ d.first ≤ i ∧ i < d.endPos then y[i-d.first]?
      else if r = a.root ∧ a.first ≤ i ∧ i < a.endPos then x[i-a.first]?
      else (cells w r)[i]? := by
  have q' : permitted (put true w a x) d y = true := by
    simpa only [permitted,stable p] using q
  rw [visible q',visible p]

-- No target-side premises. The same theorem applies to a checked
-- statement in any engine already linked by 8.2 and 8.3.
theorem composed (h : Link a b f) (c : Config) (sig : Signal World)
    (s : Assignment (Term I))
    (ok : check (shape (extend a (ThorPlaceOps.engine false c)).signatureOf) c.word s = true) :
    let g := lower (Sum.map f (id : ThorPlaceOps.At → _))
    let src := extend a (ThorPlaceOps.engine false c)
    let dst := extend b (ThorPlaceOps.engine true c)
    check (inspect dst.signatureOf) c.word (emit g s) = true ∧
    (∀ w, target (execute dst sig) c.word (emit g s) w = source (evaluate src sig) c.word s w) ∧
    (∀ w u xs, execute dst sig (g s.rhs) w = .ok u xs → xs.length = s.dst.length) :=
  ⟨checkedTarget (addPlaces h c) ok,
    assignment (preserved (addPlaces h c) sig) _ _,
    fun _ _ _ out => arity (addPlaces h c) sig ok out⟩

open ThorExpressionLink (Context front back translate Inputs)
theorem canonical (c : Context) (s : Assignment (Term Inputs)) (w : World) :
    target (execute (extend (back c) (ThorPlaceOps.engine true c.cfg)) c.exit) c.cfg.word
      (emit (lower (Sum.map (translate (ThorTyped.lower c.cfg)) id)) s) w =
    source (evaluate (extend (front c) (ThorPlaceOps.engine false c.cfg)) c.exit) c.cfg.word s w :=
  assignment (preserved (addPlaces (ThorExpressionLink.link c
    (ThorTyped.Contexts.canonical c.cfg)) c.cfg) c.exit) _ _ _

theorem initializer {read i flag e flows} (h : Link a b f) (c) (sig : Signal World)
    (p : Supports (extend a (ThorPlaceOps.engine false c)).signatureOf read i flag e)
    (access : ThorLocalAccess.sources i.layout i.scope i.store i.other e = some flows) :
    ThorComposition.Ready (domain World) i flag
      (family (extend a (ThorPlaceOps.engine false c)) (extend b (ThorPlaceOps.engine true c))
        (Sum.map f id) sig read) e :=
  ready (addPlaces h c) sig p access

-- Continue only after a successful, representable declaration. The
-- binding allocator is supplied by the region, and sees the same rows
-- (including scoped captures) before the first place is evaluated.
open ThorLocalEmission (Writes Pending Effect)
variable {A C : Type}
def resume (install : Writes Value → World → World) (k : World → Outcome) :
    Effect World Value A → Outcome × Option (Pending A)
  | .bind u rows ps => (k (install rows u),some ps)
  | .leave code u => (.leave code u,none)
  | .diverge u => (.diverge u,none)

theorem afterLocal {dom i family it o out cleanup cs}
    (decl : ThorComposition.Composed (W := World) (V := Value) (C := C)
      dom i family it o out cleanup cs)
    (h : Link a b f) (c : Config) (sig : Signal World) (s : Assignment (Term I))
    (install : Writes Value → World → World)
    (zero ambient capture w) (pending : Pending A) :
    let part := ThorLocalTyping.parts it.tree
    let valid := ThorExpressionSlots.prepare false c.word part.initializers.isEmpty o.slots
      (ThorLocalEmission.evaluate family.source part.initializers w)
    let valid' := ThorExpressionSlots.prepare true c.word cs.isEmpty o.slots
      (ThorComposition.stack family cs w [])
    let rt := fun b => ThorExpressionSlots.runtime b c.word zero ambient capture
    let first := ThorLocalEmission.sourceRun (rt false) part o.slots cleanup family.source w pending
    let emitted := ThorComposition.run (rt true) out o family cs w pending
    let dst := extend b (ThorPlaceOps.engine true c)
    let src := extend a (ThorPlaceOps.engine false c)
    let g := lower (Sum.map f (id : ThorPlaceOps.At → _))
    valid' = valid ∧
    (valid' >>= fun _ => emitted.map (resume install
      (target (execute dst sig) c.word (emit g s)))) =
    (valid >>= fun _ => first.map (resume install
      (source (evaluate src sig) c.word s))) := by
  obtain ⟨effect,srcEq,outEq⟩ := ThorExpressionSlots.effects decl c.word zero ambient capture w pending
  have same := funext (assignment (preserved (addPlaces h c) sig) c.word s)
  dsimp only
  rw [ThorExpressionSlots.prepared decl,srcEq,outEq,same]
  exact ⟨rfl,rfl⟩

open ThorPlaceBounds
open ThorSemantics (View offset contents locate element_access)
open ThorIndexStorage (Width integer)

-- Coherence with the earlier unit-stride model. The saved generation,
-- not a binding name, chooses the storage in the post-operand world.
def liftView (v : View) : Frame :=
  ⟨v.header.root,v.base,v.size,1,v.writable⟩

def unitCell (v : View) (j : Nat) : Area := ⟨v.header.root,j,1,v.writable⟩

theorem address {c : Config} {v : View} (norm : c.fromEnd = true)
    (size : fits c v.size) (k : Width) :
    index true c (liftView v) k =
      if -(v.size : Int) ≤ integer k ∧ integer k < v.size then
        some (unitCell v (v.base + (offset v.size (integer k)).toNat))
      else none := by
  simp only [indexSame,← ThorSemantics.element_range]
  simp only [index,liftView,bound,size,ite_true,Bool.false_eq_true,ite_false,logical,norm,
    Nat.mul_one,unitCell]
  split <;> rename_i h
  · simp only [bind,Option.bind]
    split <;> split <;> first | rfl | omega
  · rw [ite_eq_right (by omega)]
    rfl

theorem previousRead {c : Config} {v : View} {w : World}
    (norm : c.fromEnd = true) (size : fits c v.size) (k : Width)
    (ok : ThorIndex.Valid v w.state.memory) :
    let old := ThorIndex.targetRead v (integer k) w.state.memory
    match index true c (liftView v) k with
    | none => old = (.error .trap,w.state.memory)
    | some a => current w a = true ∧
        ∃ n, old = (.ok n,w.state.memory) ∧ load w a = [n] := by
  rw [ThorIndexStorage.access ok,address norm size]
  dsimp only
  by_cases h : -(v.size : Int) ≤ integer k ∧ integer k < v.size
  · simp only [ite_eq_left h]
    have lim := (ThorSemantics.element_range v.size (integer k)).mpr h
    obtain ⟨live,_,extent⟩ := ok
    have hi : v.base + (offset v.size (integer k)).toNat <
        (cells w v.header.root).length := by
      change v.base + (offset v.size (integer k)).toNat < (contents w.state.memory v.header).length
      omega
    refine ⟨?_,(cells w v.header.root)[v.base + (offset v.size (integer k)).toNat],?_,?_⟩
    · simp only [current,unitCell,Area.endPos,live,Bool.true_and]
      exact decide_eq_true (Nat.succ_le_of_lt hi)
    · have hh : v.base + (offset v.size (integer k)).toNat <
          (contents w.state.memory v.header).length := hi
      rw [List.getElem?_eq_getElem hh]; rfl
    · unfold load
      simp only [unitCell]
      rw [List.drop_eq_getElem_cons hi]
      rfl
  · simp only [ite_eq_right h]

theorem previousWrite {c : Config} {v : View} {w : World} {j : Nat}
    (norm : c.fromEnd = true) (size : fits c v.size) (k : Width)
    (ok : locate v (integer k) true w.state.memory = (.ok j,w.state.memory))
    (n : Int) :
    index true c (liftView v) k = some (unitCell v j) ∧
    permitted w (unitCell v j) [n] = true ∧
    (put true w (unitCell v j) [n]).state.memory =
      (ThorSemantics.writeAt v (integer k) n w.state.memory).2 := by
  obtain ⟨live,access,inside,atIndex,hi⟩ := (element_access ..).mp ok
  have lim : j + 1 ≤ (cells w v.header.root).length := hi
  have allowed : permitted w (unitCell v j) [n] = true := by
    simp [permitted,current,unitCell,Area.endPos,live,lim,access rfl]
  refine ⟨by rw [address norm size, ite_eq_left inside,atIndex],allowed,?_⟩
  rw [putSame allowed]
  unfold contents at hi
  simp [put,unitCell,ThorSemantics.writeAt,ThorSemantics.bind,ok,
    List.set_eq_take_append_cons_drop,hi,splice,cells,contents]

theorem previousSlice {c : Config} {v u : View} (s : ThorSemantics.World)
    (norm : c.fromEnd = true) (size : fits c v.size) (lo hi : Width)
    (ok : ThorSemantics.project v (integer lo) (integer hi) s = (.ok u,s)) :
    slice true c (liftView v) (some lo) (some hi) = some (liftView u) := by
  have range := (ThorIndexStorage.range v s (integer lo) (integer hi)).mp ⟨u,ok⟩
  obtain ⟨hb,hn,hh,hw,_⟩ := ThorIndexStorage.exact_length ok
  have a : 0 ≤ offset v.size (integer lo) ∧ offset v.size (integer lo) ≤ v.size := by omega
  have b : 0 ≤ offset v.size (integer hi) ∧ offset v.size (integer hi) ≤ v.size := by omega
  have root : v.header.loan.root = v.header.root := rfl
  rw [sliceSame]
  simp [slice,liftView,endpoint,bound,size,logical,norm,a,b,hb,hn,hh,hw,root]
  <;> first | rfl | omega

end ThorPlaceComposition
