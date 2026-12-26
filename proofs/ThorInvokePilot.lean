import ThorInvokeLink

/- The original 8.2 pilot exposes a smaller vocabulary than 8.3.
   Realize its returning calls by observing a body. A suspension is
   never reinterpreted as a result or as an external trap. -/
namespace ThorInvokePilot
open ThorCompositionPilot (Calls World Datum word dyn domain Total)
open ThorInvokePlan (Profile Call)
open ThorInvokeFrame (Header enter fresh leave)
open ThorInvokeProgram (Program Procedure compile prepare)
open ThorInvokeHistory (History observe run Completes)
open ThorInvokeLink (scalar scalarSupport)
open ThorExpressions (Value Pack)
open ThorExpressionOps (Op)
open ThorTyped (Site Key Interface)
open ThorFrontInfer (Ty)
open ThorLocalTyping (boolean)
open ThorComposition (TypedPack)
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def num (n : Int) : Value := ⟨word,[n]⟩
def kind : Datum → Ty
  | .number _ => word
  | .flag _ => boolean
  | .owner _ => dyn

def encode : Datum → Value
  | .number n => num n
  | .flag b => ThorExpressions.bit b
  | .owner g => ⟨dyn,[g]⟩

theorem shape (xs : List Datum) : (xs.map encode).map Value.ty = xs.map kind := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [List.map_cons,ih] <;> rfl

theorem typed (h : Interface) (xs : List Datum) :
    TypedPack (domain h).has xs (xs.map kind) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    apply TypedPack.cons _ ih
    cases x <;> rfl

def request (p : Site) (k : Key) (ts : List Ty) : Call :=
  ⟨p,.direct k,{args := [word],results := ts},[⟨"arg",word,.required⟩],[⟨word,none⟩],[]⟩

abbrev Endpoint := Site → Key → List Ty → Int → World → History
def front (lib : ThorValues.MathPow) (ds : Program Op) : Endpoint :=
  fun p k ts x w => observe (scalar false lib) lib ds (request p k ts) [num x] w
def back (lib : ThorValues.MathPow) (ds : Program Op) : Endpoint :=
  fun p k ts x w => run (scalar true lib) lib (compile (fun _ => id) ds)
    (prepare (request p k ts)) [num x] w

theorem endpoints (lib ds) : back lib ds = front lib ds :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    ThorInvokeHistory.histories (scalarSupport lib) ..

-- Only offer a returning interface when the bodies actually produce
-- representable packs. A witness can depend on the argument and state.
abbrev Exports := Key → Option (List Ty)
def Returns (f : Endpoint) (exports : Exports) :=
  ∀ k ts, exports k = some ts → ∀ p x w,
    ∃ (u : World) (vs : List Datum), Completes (f p k ts x w) (.ok u (vs.map encode))

-- No fallback value for an incomplete observation. Lookup of a missing
-- export is outside the advertised signature.
noncomputable def adapter (f : Endpoint) (exports : Exports) (done : Returns f exports) :
    Calls where
  signatureOf := exports
  apply p k x w :=
    match e : exports k with
    | none => .leave 0 w
    | some ts =>
      let r := done k ts e p x w
      .ok r.choose r.choose_spec.choose

theorem agreement (lib ds exports) (ok : Returns (front lib ds) exports) :
    adapter (back lib ds) exports (by rw [endpoints]; exact ok) =
      adapter (front lib ds) exports ok := by
  have eq : ∀ f, f = front lib ds → ∀ h, adapter f exports h =
      adapter (front lib ds) exports ok := by
    intro f e h
    subst f
    rfl
  exact eq _ (endpoints lib ds) _

theorem total (h lib ds exports) (done : Returns (front lib ds) exports) :
    Total h (adapter (front lib ds) exports done) := by
  intro k ts e p x w
  change exports k = some ts at e
  let r := done k ts e p x w
  have ok := r.choose_spec.choose_spec
  obtain ⟨l,n,eq⟩ := ok.1.2
  have t : (r.choose_spec.choose.map encode).map Value.ty = ts := by
    cases n with
    | zero => contradiction
    | succ n =>
      exact (ThorInvokeProgram.recursion (scalarSupport lib) lib ds l (n+1)).typed
        (request p k ts) [num x] w rfl _ _ eq
  rw [shape] at t
  change List.map kind _ = ts at t
  simp only [adapter]
  split
  · grind
  · rename_i us found
    have ht := Option.some.inj (e.symm.trans found)
    subst us
    exact Eq.mp (congrArg (TypedPack (domain h).has r.choose_spec.choose) t)
      (typed h r.choose_spec.choose)


-- A complete instance for all input values, sites and initial memories.
-- The body is a bare return of its two named, zero-initialized slots.
def first : Key := ⟨0,0,0⟩
def kinds := [word,boolean]
def emptyPair : Procedure Op :=
  ⟨{profile := {args := [word],results := kinds}, cfg := {},
     results := [(("n",0),num 0),(("ok",1),ThorExpressions.bit false)]},
   fun _ => .exec (.bare ⟨0,1,2⟩)⟩
def program : Program Op := [(first,emptyPair)]
def exports : Exports := fun k => if k = first then some kinds else none

def entry (p x w) := enter first p [num x] [x,0,0] w
def output := [num 0,ThorExpressions.bit false]

theorem bare (lib p x w) :
    front lib program p first kinds x w 0 1 =
      .ok (leave (fresh w) first p output (entry p x w)) output := by
  let rs := (ThorInvokeFrame.environment lib emptyPair.header
    (ThorInvokeFrame.layout (fresh w) emptyPair.header [num x]) p).results
  let atExit := ThorRegionExit.capture rs ⟨0,1,2⟩ (entry p x w)
  change ThorInvokeFrame.deliver (fresh w) first p emptyPair.header.profile
    (ThorRegionExit.finish rs atExit) = _
  have ready : atExit = ⟨.send ⟨0,1,2⟩ output,entry p x w⟩ := by
    have a := ThorInvokeFrame.newFrame first p [num x] [x,0,0] w
    have live : (entry p x w).state.memory.heap.alive (fresh w) = true := a.2.1
    have mem : ThorPlaceMemory.cells (entry p x w) (fresh w) = [x,0,0] := a.2.2.1
    simp [atExit,ThorRegionExit.capture,ThorRegionExit.snapshot,ThorRegionExit.readSlots,
      rs,ThorInvokeFrame.environment,ThorInvokeFrame.layout,ThorInvokeFrame.offsets,
      ThorInvokeFrame.flat,emptyPair,output,num,ThorExpressions.bit,ThorPlaceMemory.current,
      ThorPlaceMemory.load,ThorPlaceBounds.Area.endPos,live,mem]
  rw [ready]
  rfl


theorem produces (lib) : Returns (front lib program) exports := by
  intro k ts h p x w
  simp only [exports] at h
  split at h
  · rename_i eq
    subst k
    cases h
    exact ⟨_,[.number 0,.flag false],⟨(fun _ bad => nomatch bad),0,1,bare lib p x w⟩,
      fun _ bad => nomatch bad⟩
  · contradiction

theorem realized (lib h) :
    Total h (adapter (back lib program) exports (by rw [endpoints]; exact produces lib)) := by
  rw [agreement lib program exports (produces lib)]
  exact total h lib program exports (produces lib)

-- The separate one-word import of 8.2 observes the reply and encapsulates
-- private storage. Only use it for an isolated scalar computation. The
-- import gets no caller memory and cannot update it. Preserve history.
def imported (f : Endpoint) (k : Key) (n : Int) (log : List ThorTyped.Event) :=
  f ⟨0,0,1⟩ k [word] n {state := {events := log}}

def Replies (f : Endpoint) (k : Key) :=
  ∀ n log, ∃ (x : Int) (w : World), Completes (imported f k n log) (.ok w [num x])

noncomputable def provide (i : ThorTyped.Input) (f : Endpoint) (k : Key)
    (done : Replies f k) : ThorTyped.Input :=
  {i with oracle := fun key n log =>
    if key == k then .returns (done n log).choose else i.oracle key n log}

theorem scalarReply (c i f k) (done : Replies f k) (p n s) :
    ThorTyped.invoke c (provide i f k done) p k (.num n) s =
      let v := c.wrap (done n s.events).choose
      ⟨.normal (.num v),{s with events := s.events ++ [.call p k n,.reply k v]}⟩ := by
  simp [ThorTyped.invoke,provide]

theorem scalarImport (i lib ds k) (done : Replies (front lib ds) k) :
    provide i (back lib ds) k (by rw [endpoints]; exact done) =
      provide i (front lib ds) k done := by
  have eq : ∀ f, f = front lib ds → ∀ h, provide i f k h =
      provide i (front lib ds) k done := by
    intro f e h
    subst f
    rfl
  exact eq _ (endpoints lib ds) _


-- Derive an import from an actual body that loads its argument and
-- stores it into its own result slot. The proof is uniform in the
-- history and the input, including zero and negative words.
def echo : Procedure Op :=
  ⟨{profile := {args := [word],results := [word]}, cfg := {},results := [(("x",0),num 0)]},
    fun l =>
      let arg := l.args.headD ⟨0,0,0,false⟩
      .exec (.give ⟨0,1,2⟩ (ThorPlaceOps.readAt ⟨0,1,2⟩ word
        (ThorPlaceOps.localAt ⟨0,1,2⟩ word arg)))⟩

theorem echoes (lib p x w) :
    ∃ u, front lib [(first,echo)] p first [word] x w 0 1 = .ok u [num x] := by
  let state := enter first p [num x] [x,0] w
  let dst : ThorPlaceBounds.Area := ⟨fresh w,1,1,true⟩
  let src : ThorPlaceBounds.Area := ⟨fresh w,0,1,true⟩
  have a := ThorInvokeFrame.newFrame first p [num x] [x,0] w
  have live : state.state.memory.heap.alive (fresh w) = true := a.2.1
  have mem : ThorPlaceMemory.cells state (fresh w) = [x,0] := a.2.2.1
  have input : ThorPlaceMemory.current state src = true := by
    simp [ThorPlaceMemory.current,src,live,mem,ThorPlaceBounds.Area.endPos]
  have dest : ThorPlaceMemory.current state dst = true := by
    simp [ThorPlaceMemory.current,dst,live,mem,ThorPlaceBounds.Area.endPos]
  have copy : ThorPlaceMemory.load state src = [x] := by
    simp [ThorPlaceMemory.load,src,mem]
  refine ⟨leave (fresh w) first p [num x] (ThorPlaceMemory.put false state dst [x]),?_⟩
  let rs := (ThorInvokeFrame.environment lib echo.header
    (ThorInvokeFrame.layout (fresh w) echo.header [num x]) p).results
  let ev := ThorExpressions.evaluate (ThorInvokeProgram.src (scalar false lib)
    (ThorInvokeProgram.source (scalar false lib) lib [(first,echo)] 0 0) {}) ThorRegionExit.signal
  let read : ThorInvokeProgram.Term Op := ThorPlaceOps.readAt ⟨0,1,2⟩ word (ThorPlaceOps.localAt ⟨0,1,2⟩ word src)
  have get : ev read state = .ok state [num x] := by
    change ThorExpressions.next (ThorPlaceOps.finish ⟨0,1,2⟩ state (ThorPlaceOps.ptr word)
      (ThorPlaceOps.saved state word src)) (fun u vs =>
        ThorPlaceOps.finish ⟨0,1,2⟩ u word (ThorPlaceOps.operate false {} u (.deref word) vs)) = _
    simp only [ThorPlaceOps.saved,input,ite_true,ThorPlaceOps.finish,ThorExpressions.next]
    change ThorPlaceOps.finish _ _ _ (ThorPlaceOps.operate false {} state (.deref word)
      [ThorPlaceBounds.pointer (ThorPlaceOps.ptr word) src]) = _
    rw [ThorPlaceOps.operate,ThorPlaceBounds.captured]
    simp only [input,ite_true,copy]
    rfl
  let r := ThorRegionExit.bindOut false
    (ThorInvokeFrame.environment lib echo.header
      (ThorInvokeFrame.layout (fresh w) echo.header [num x]) p)
    (ev read state) (ThorRegionExit.returned false {} rs ⟨0,1,2⟩)
  change ThorInvokeFrame.deliver (fresh w) first p echo.header.profile (ThorRegionExit.finish rs r) = _
  unfold r
  rw [get]
  have store : ThorPlaceMemory.write false p dst [x] state =
      .ok (ThorPlaceMemory.put false state dst [x]) [] := by
    change (if ThorPlaceMemory.current state dst then _ else _) = _
    rw [dest]
    rfl
  have commit : ThorAssignments.sourceStores ⟨0,1,2⟩ .w64 rs.slots [num x] state =
      .ok (ThorPlaceMemory.put false state dst [x]) [] := by
    change ThorExpressions.next (ThorPlaceMemory.write false p dst [x] state)
      (fun u _ => ThorAssignments.commit ⟨0,1,2⟩ [] [] u) = _
    rw [store]
    rfl
  change ThorInvokeFrame.deliver (fresh w) first p echo.header.profile
    (ThorRegionExit.finish rs (ThorRegionExit.returned false {} rs ⟨0,1,2⟩ [num x] state)) = _
  have convert : ThorExpressionSlots.checked false .w64
      (rs.slots.map ThorAssignments.Saved.slot) [num x] = some [num x] := rfl
  simp only [ThorRegionExit.returned,
    convert,Bool.false_eq_true,ite_false,commit]
  rfl


theorem replies (lib) : Replies (front lib [(first,echo)]) first := by
  intro n log
  obtain ⟨u,ok⟩ := echoes lib ⟨0,0,1⟩ n {state := {events := log}}
  exact ⟨n,u,⟨(fun _ bad => nomatch bad),0,1,ok⟩,fun _ bad => nomatch bad⟩

theorem echoReply (lib i c p n s) :
    ThorTyped.invoke c
      (provide i (back lib [(first,echo)]) first (by rw [endpoints]; exact replies lib))
      p first (.num n) s =
      ⟨.normal (.num (c.wrap n)),{s with events := s.events ++ [.call p first n,.reply first (c.wrap n)]}⟩ := by
  rw [scalarImport i lib _ _ (replies lib),scalarReply]
  let r := replies lib n s.events
  let w : World := {state := {events := s.events}}
  obtain ⟨v,ok⟩ := echoes lib ⟨0,0,1⟩ n w
  have stable := (ThorInvokeLink.canonical lib [(first,echo)] (request ⟨0,0,1⟩ first [word])
    [num n] w)
  have h : ThorInvokeHistory.Stable (imported (front lib [(first,echo)]) first n s.events) := by
    rw [← endpoints]
    exact stable.2.1
  have eq := ThorInvokeHistory.unique h r.choose_spec.choose_spec.1
    (x := .ok _ _) (y := .ok v [num n]) ⟨(fun _ bad => nomatch bad),0,1,ok⟩
  have selected : r.choose = n := by simpa [num] using (ThorLocalEmission.Result.ok.inj eq).2
  exact congrArg (fun x : Int => (⟨.normal (.num (c.wrap x)),
    {s with events := s.events ++ [.call p first n,.reply first (c.wrap x)]}⟩ :
      ThorTyped.Observation)) selected

end ThorInvokePilot
