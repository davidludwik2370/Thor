import ThorRegionLocal
import translation_places

namespace RegionTests
open PlaceTests
open ThorRegionExit (Result Env Exit)
open ThorRegionCode (Stmt Code)
open ThorRegionSwitch (Rows)
open ThorExpressions (bit)
open ThorLocalTyping (boolean)
open ThorRegionLoops (Loop)

set_option maxRecDepth 40000
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

def env (late := false) : Env :=
  ⟨{},⟨[⟨p 50,(("n",0),el),some (area 1 0 1)⟩,
         ⟨p 51,(("err",1),el),some (area 1 1 1)⟩],[num 0,num 0],late⟩,
    fun | 0 => .propagate (p 60) el
        | 1 => .branch .again 1 (p 61)
        | 2 => .branch .stop 1 (p 62)
        | k => .panic (p (60+k)),lib⟩

abbrev S := Stmt Expr
def compiled (s : S) := ThorRegionCode.lower (ThorExpressions.lower id) s
def engine (e : Env) := ThorExpressions.execute (ops true e.cfg) ThorRegionExit.signal
def machine (c : Code (ThorExpressions.Target _)) (n := 8) (e := env false) :=
  ThorRegionProof.delivered e (engine e) c initial n
def go (s : S) (n := 8) (e := env false) := machine (compiled s) n e
def interpreted (s : S) (n := 8) (e := env false) :=
  ThorRegionProof.observe e (ThorExpressions.evaluate (ops false e.cfg) ThorRegionExit.signal)
    s initial n
def trace (r : Result) := marks (.ok r.world [])
def state (r : Result) := data (.ok r.world [])
def errorAt (r : Result) := failure (.ok r.world [])
def obs (r : Result) := (r.exit,recorded (.ok r.world []))
def note (k : Nat) (mode := Change.mark) : S := .exec (.effect (mark k 0 mode))
def test (k : Nat) (b : Bool) : Expr := action k .mark [bit b]
def bare : S := .exec (.bare (p 30))
def give : S := .exec (.give (p 31) (action 4 .mark [num 5,num 6]))
def replacement := note 9 (.replace (area 1 0 2) [8,0])
def recover (k : Nat) (v : Int := 5) : Expr :=
  .recover ⟨el,true,some k⟩ (action 2 .mark [num 12,num v]) (mark 99 99)
def send (k : Nat) : S := .exec (.effect (recover k))

def nested (s : S) : S := .deferred replacement (.deferred (note 8) (.seq s (note 7)))
example : (go (nested bare)).exit = .send (p 30) [num 2,num 3] := by decide +kernel
example : (go (nested give)).exit = .send (p 31) [num 5,num 6] := by decide +kernel
example : state (go (nested give)) = [8,0,5] := by decide +kernel
example : trace (go (nested give)) = [4,8,9] := by decide +kernel
example : (go (nested give) 1 (env true)).exit = .send (p 31) [num 8,num 0] := by decide +kernel
example : (go (nested (send 0))).exit = .send (p 60) [num 2,num 5] := by decide +kernel
example : (go (nested (send 0)) 1 (env true)).exit = .send (p 60) [num 8,num 0] := by decide +kernel
example : trace (go (nested (send 0))) = [2,8,9] := by decide +kernel
example : trace (go (nested (.exec (.effect (recover 0 0))))) = [2,7,8,9] := by decide +kernel
example : errorAt (go (nested (send 3))) = some (p 63,.panic) := by decide +kernel
example : trace (go (nested (send 3))) = [2] := by decide +kernel
example : trace (go (nested (.deferred (note 6 .stop) give))) = [4,6] := by decide +kernel
example : (go (nested (.deferred (note 6 .spin) give))).exit = .diverged := by decide +kernel
example : trace (go (nested (.deferred (note 6 .spin) give))) = [4,6] := by decide +kernel

def rows : Rows Expr :=
  [[⟨.relation el .eq,mark 1 1⟩,⟨.relation el .eq,mark 2 2⟩],
   [],[⟨.interval el true false,action 3 .mark [num 3,num 5]⟩]]
def jump (k : ThorRegionExit.Jump) (label : Nat) : S := .exec (.branch k label (p 41))
def sw (i : Int) : S := .switch (p 40) 7 (mark 0 i) rows .next fun
  | 0 => .deferred (note 6) (.seq (note 4) (jump .fall 7))
  | 1 => note 7
  | _ => note 8
example : trace (go (sw 0)) = [0,1,2,3,7] := by decide +kernel
example : trace (go (sw 1)) = [0,1,4,6,7] := by decide +kernel
example : trace (go (sw 2)) = [0,1,2,4,6,7] := by decide +kernel
example : trace (go (sw 5)) = [0,1,2,3,8] := by decide +kernel
example : obs (go (sw 5)) = obs (interpreted (sw 5)) := by decide +kernel
def noMatch (m : ThorRegionCode.Miss) : S :=
  .switch (p 40) 7 (mark 0 9) [rows.head!] m (fun _ => note 3)
example : (go (noMatch .next)).exit = .normal := by decide +kernel
example : errorAt (go (noMatch .impossible)) = some (p 40,.panic) := by decide +kernel

-- Capture the two overlapping places before the selector. A bare break
-- drops both writes and still reaches the assignment's continuation.
def choice (i : Int) : S :=
  .seq (.exec (.choice (p 72) [dest 70 (pos (mark 10 (-1))),dest 71 (pos (mark 11 2))]
    ⟨mark 0 i,rows,fun k => if k == 0 then none else some (.pair (mark 4 7) (mark 5 9))⟩))
    (note 6)
example : state (go (choice 1)) = [2,3,5] := by decide +kernel
example : trace (go (choice 1)) = [10,11,0,1,6] := by decide +kernel
example : trace (go (choice 4)) = [10,11,0,1,2,3,4,5,6] := by decide +kernel
example : state (go (choice 4)) = [2,3,9] := by decide +kernel
example : obs (go (choice 4)) = obs (interpreted (choice 4)) := by decide +kernel

def assigning (a b : Expr) : S :=
  .deferred (note 9) (.exec (.assign (stmt [dest 70 (pos a),dest 71 (pos (mark 3 1))]
    (.pair (mark 4 33) b))))
example : trace (go (assigning (recover 0) (mark 6 24))) = [2,9] := by decide +kernel
example : trace (go (assigning (mark 1 0) (recover 0))) = [1,3,4,2,9] := by decide +kernel
example : state (go (assigning (mark 1 0) (recover 0))) = [2,5,5] := by decide +kernel
example : state (go (assigning (mark 1 0) (recover 0 0))) = [33,12,5] := by decide +kernel

def iter : Loop := ⟨p 20,1,none⟩
def counter (t : String) : ThorRegionLoops.Counter :=
  ⟨p 29,ThorLocalTyping.atom t,fun v => fun w =>
    .mk .normal (ThorPlaceMemory.put true w (area 1 0 1) v.cells)⟩
def unchecked : Env := {(env false) with cfg := {checked := false,assertions := false}}
def indexAt (t : String) (n : Nat) (reached := true) : Result :=
  ThorRegionLoops.cycle unchecked ⟨p 20,1,some (counter t)⟩ (engine unchecked)
    (fun _ => .push [bit reached]) (ThorRegionExit.jump .stop 1 (p 28)) ThorRegionExit.pass 1 n initial
example : state (indexAt "i8" 127) = [127,3,5] := by decide +kernel
example : errorAt (indexAt "i8" 128) = some (p 29,.panic) := by decide +kernel
example : state (indexAt "i8" 128 false) = [2,3,5] := by decide +kernel
example : state (indexAt "u8" 255) = [255,3,5] := by decide +kernel
example : errorAt (indexAt "u8" 256) = some (p 29,.panic) := by decide +kernel

def looping (s : S) : S :=
  .deferred (note 9) (.loop iter (fun i => test 1 (i < 2))
    (.deferred (note 3) (.seq s (note 4))) (note 7))
example : trace (go (looping (send 1))) = [1,2,3,7,1,2,3,7,1,9] := by decide +kernel
example : trace (go (looping (send 2))) = [1,2,3,9] := by decide +kernel
example : trace (go (looping (send 0))) = [1,2,3,9] := by decide +kernel
example : trace (go (looping (send 3))) = [1,2] := by decide +kernel
example : trace (go (looping (send 1)) 2) = [1,2,3,7,1,2,3,7] := by decide +kernel
example : (go (looping (send 1)) 2).exit = .pending (p 20) := by decide +kernel
example : trace (go (looping (send 1)) 0) = [] := by decide +kernel
example : (go (looping (jump .stop 2))).exit = .jump .stop 2 (p 41) := by decide +kernel
example : (go (.block 2 (looping (jump .stop 2)))).exit = .normal := by decide +kernel
example : trace (go (looping (looping (note 5))) 1) = [1,1,5,4,3,7] := by decide +kernel
example : trace (go (looping (looping (note 5))) 3) =
    [1,1,5,4,3,7,1,5,4,3,7,1,9,4,3,7,1,1,5,4,3,7,1,5,4,3,7,1,9,4,3,7,1,9] := by decide +kernel

-- A pending suffix can be inside a cleanup as well as inside the body.
def spin : S := .loop iter (fun _ => test 6 true) (note 3) .skip
example : trace (go (nested (.deferred spin give)) 3) = [4,6,3,6,3,6,3] := by decide +kernel
example : (go (nested (.deferred spin give)) 3).exit = .pending (p 20) := by decide +kernel

def locals : ThorRegionLocal.Bindings Nat :=
  ⟨fun _ w => w, fun name allocator => ThorRegionCode.source (env false)
    (ThorExpressions.evaluate (ops false {}) ThorRegionExit.signal) 1 (note (allocator+name.2))⟩
def declared (s : S) := ThorRegionLocal.after (env false) (engine (env false))
  2 (compiled s) locals [locals.release ("outer",1) 90]
def localOwner (s : S) := declared s (.bind initial [] [(("b",2),40),(("a",1),30)])
example : trace (localOwner (nested give)) = [4,8,9,42,31,91] := by decide +kernel
example : trace (localOwner spin) = [6,3,6,3] := by decide +kernel
example : trace (declared give (.leave 5 {initial with exit := some (.returned (.num 7))})) =
  [91] := by decide +kernel
example : trace (declared give (.leave 1 initial)) = [] := by decide +kernel

-- Deliberately alter emitted instructions, independently of source lowering.
abbrev C := Code (ThorExpressions.Target (Sum Ops ThorPlaceOps.At))
def bad (s : S) (c : C) : Prop := obs (machine c) ≠ obs (interpreted s)
instance (s c) : Decidable (bad s c) := by unfold bad; infer_instance
example : bad (nested give) (.push (compiled (note 8)) (.push (compiled replacement)
  (compiled give))) := by decide +kernel
example : bad (nested give) (.push (compiled replacement) (compiled give)) := by decide +kernel
example : bad (nested give) (.chain (compiled replacement)
  (.push (compiled (note 8)) (compiled give))) := by decide +kernel
example : bad (nested give) (.push (compiled replacement)
  (.push (compiled (note 8)) (.action (.deliver (p 31))))) := by decide +kernel
example : bad (sw 1) (.chain (compiled (note 0)) (compiled (sw 1))) := by decide +kernel
def reverseTests : C → C
  | .dispatch s l x t m arms => .dispatch s l x {t with code := t.code.reverse} m arms
  | c => c
example : bad (sw 1) (reverseTests (compiled (sw 1))) := by decide +kernel
def redirectDefault : C → C
  | .dispatch s l x t m arms => .dispatch s l x {t with defaultAt := some 0} m arms
  | c => c
example : bad (sw 0) (redirectDefault (compiled (sw 0))) := by decide +kernel
example : bad (jump .stop 1) (.action (.transfer .stop 1 (p 99))) := by decide +kernel
example : bad (looping (jump .stop 1)) (compiled (looping (jump .stop 2))) := by decide +kernel
example : bad (looping (jump .again 1)) (compiled (looping (jump .stop 1))) := by decide +kernel
example : bad (looping (note 2)) (.push (compiled (note 9))
    (.cycle iter (fun i => .push [bit (i < 2)]) (compiled (note 2)) .nop)) := by decide +kernel
example : bad spin (.action (.discard (ThorExpressions.lower id (mark 6 0 .spin)))) := by decide +kernel
example : obs (machine (compiled (nested bare)) 1 (env true)) ≠
    obs (interpreted (nested bare) 1 (env false)) := by decide +kernel

-- Independent trace expectations generated by test_translation_regions.py.
def route : Nat → S
  | 0 => note 2
  | 1 => jump .again 1
  | 2 => jump .stop 1
  | 3 => give
  | 4 => send 0
  | 5 => jump .stop 9
  | 6 => note 2 .stop
  | 7 => note 2 .spin
  | 8 => .deferred (note 2 .stop) give
  | _ => bare

def scenario (count mode : Nat) (take : Bool) : S :=
  .deferred (note 9) (.seq
    (.block 9 (.deferred (note 8)
      (.loop iter (fun i => test 1 (i < count))
        (.deferred (note 3)
          (.seq (.branch (p 70) (test 5 take) (.deferred (note 6) (route mode)) (note 0))
                (note 4))) (note 7))))
    (note 10))

def matchesTrace (count mode depth : Nat) (take : Bool) (expected : Exit) (events : List Int) :=
  let s := scenario count mode take
  let r := go s depth
  (r.exit,trace r) = (expected,events) ∧ obs r = obs (interpreted s depth)
instance (c m n b e xs) : Decidable (matchesTrace c m n b e xs) := by
  unfold matchesTrace
  infer_instance

end RegionTests

namespace RegionTests
open PlaceTests
open ThorRegionProof
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

-- The primitive does not return. In particular, seeing the same
-- divergent outcome at all depths must not witness finite completion.
def primitive : History := fun n => interpreted (nested (note 1 .spin)) n
example : Diverges primitive := .inr ⟨0,by decide +kernel⟩
example : ¬ ∃ r, Completes primitive r :=
  (outcome (stable _ _ _ _)).mp (.inr ⟨0,by decide +kernel⟩ :
    Diverges (observe (env false)
      (ThorExpressions.evaluate (ops false {}) ThorRegionExit.signal) (nested (note 1 .spin)) initial))

-- Verified replacement under multiple ambient cleanup stacks.
def noop : C := .chain .nop .nop
theorem noopSame (e) : Same e (engine e) .nop noop := by
  intro n
  rfl
example (e n fs) :
    ThorRegionCode.execute e (engine e) n
      (.push .nop (.cycle iter (fun _ => .push [ThorExpressions.bit true])
        (.push (compiled (note 6)) .nop) .nop)) fs =
    ThorRegionCode.execute e (engine e) n
      (.push noop (.cycle iter (fun _ => .push [ThorExpressions.bit true])
        (.push (compiled (note 6)) noop) noop)) fs :=
  replace (.push (.checked (noopSame e))
    (.cycle _ _ (.push (.checked (fun _ => rfl)) (.checked (noopSame e)))
      (.checked (noopSame e)))) n fs

end RegionTests

namespace RegionTests
open PlaceTests
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

set_option synthInstance.maxSize 512
-- An implicit scope exit has its own location. A break only triggers
-- cleanup up to its matching boundary. A return crosses both scopes.
def atExit (k : Nat) (s : S) : S := .located (p k) (fun loc => note loc.first) s
def both (s : S) : S := atExit 51 (.block 2 (atExit 52 s))
example : trace (go (both .skip)) = [52,51] := by decide +kernel
example : trace (go (both (jump .stop 2))) = [41,51] := by decide +kernel
example : trace (go (both (jump .stop 3))) = [41,41] := by decide +kernel
example : trace (go (both bare)) = [30,30] := by decide +kernel
example : trace (go (both give) 1 (env true)) = [4,31,31] := by decide +kernel
example : trace (go (both (send 0))) = [2,60,60] := by decide +kernel
example : trace (go (both (send 3))) = [2] := by decide +kernel
example : trace (go (both spin) 1) = [6,3] := by decide +kernel
example : trace (go (looping (atExit 55 (send 1)))) = [1,2,61,3,7,1,2,61,3,7,1,9] :=
  by decide +kernel
example : obs (go (both (jump .stop 2))) = obs (interpreted (both (jump .stop 2))) :=
  by decide +kernel
example : bad (both (jump .stop 2)) (compiled (.deferred (note 51)
    (.block 2 (.deferred (note 52) (jump .stop 2))))) := by decide +kernel

end RegionTests
