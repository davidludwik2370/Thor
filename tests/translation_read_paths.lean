import ThorFlow
import ThorCertificate
open ThorIdentity ThorFlow ThorSemantics

-- Querying a layout before the length and element type are known must fail.
def scalar := TypeTerm.atom "int" 8 8
def sized := TypeTerm.sized "N" (.variable "T")
example : canonical (fun k => if k == "N" then some (.ordinal 3) else some scalar) sized =
    .fixed 3 scalar := by decide
example : canonical (fun _ => some (.ordinal (-1))) sized ≠ .fixed 0 scalar := by decide
example : canonical (fun _ => some scalar) sized ≠ .fixed 8 scalar := by decide
example : measure 8 sized ⟨0,1⟩ = none := by decide

namespace Extents
open ThorDispatch
def n : LengthExpr := .lookup "N"
def m : LengthExpr := .lookup "M"
def grow : LengthExpr := .add n (.number 1)
def net : LengthExpr := .sub (.mul grow (.number 2)) (.number 1)
def binds (a b : Int) : Env := fun k =>
  if k == "N" then some (.ordinal a) else if k == "M" then some (.ordinal b) else some scalar
example : canonical (binds 2 3) (.computed grow (.variable "T")) = .fixed 3 scalar := by decide
example : canonical (binds 3 2) (.computed net scalar) = .fixed 7 scalar := by decide
example : canonical (binds 0 1) (.computed (.sub m (.number 1)) scalar) = .fixed 0 scalar := by decide
example : (LengthExpr.sub (.number 1) m).count (binds 0 2) = none := by decide
example : (LengthExpr.sub m n).count (binds 2 1) = none := by decide
example : (LengthExpr.mul (.number 0) m).count (fun _ => none) = none := by decide
example : grow.count (binds (-1) 0) = none := by decide
example : n.count (fun _ => some scalar) = none := by decide
example : grow.count (binds 9223372036854775807 0) = none := by decide
example : (LengthExpr.add (.neg m) n).count (binds 3 2) = some 1 := by decide
example : layout 8 (.computed grow scalar) = none := by decide
example : layout 8 (canonical (binds 2 3) (.computed grow scalar)) = some ⟨24,8⟩ := by decide
example : layout 8 (.computed (.number (-1)) scalar) = none := by decide
example : layout 8 (.fixed 1152921504606846976 scalar) = none := by decide
example : layout 8 (.fixed 0 (.computed grow scalar)) = none := by decide
example : layout 8 (.fixed 0 scalar) = some ⟨0,8⟩ := by decide

def input (t : TypeTerm) : Formal := ⟨"a",t,none,false⟩
def arg (size : Nat) : Actual := ⟨none,.fixed size scalar⟩
def trial (first : TypeTerm) (x : LengthExpr) : Instance :=
  ⟨⟨"f",[input first,⟨"b",.computed n scalar,none,false⟩],.field "" (.computed x scalar) .empty⟩,
    [("N",.ordinal 2)],[],[],false⟩
def bindN := TypeTerm.sized "N" scalar
example : canonical (binds 9223372036854775808 0) bindN = bindN := by decide
example : canonical (binds 9223372036854775807 0) bindN = .fixed 9223372036854775807 scalar := by decide
example : callbackInputs (.header "proc" 1 (.field "params" (.computed n scalar) .empty)) = [] := by decide
example : callbackInputs (.header "proc" 1 (.field "params" bindN .empty)) = ["N"] := by decide
example : (trial bindN grow).valid [arg 2,arg 2] = true := by decide
example : (trial bindN grow).derive.results = .field "" (.fixed 3 scalar) .empty := by decide
example : (trial bindN grow).valid [arg 2,arg 3] = false := by decide
example : (trial bindN grow).valid [arg 1,arg 1] = false := by decide
-- Equal observed sizes cannot introduce an otherwise missing binder.
example : (trial (.computed n scalar) grow).valid [arg 2,arg 2] = false := by decide
example : (trial bindN (.add m n)).valid [arg 2,arg 2] = false := by decide
example : (trial bindN (.sub n (.number 3))).valid [arg 2,arg 2] = false := by decide
example : (trial bindN (.number (-1))).valid [arg 2,arg 2] = false := by decide
end Extents

-- Both the direct rule and the lowered check exclude the upper endpoint.
example (d : Bool) : elementIndex 3 (-3) d = some 0 := by cases d <;> decide
example (d : Bool) : elementIndex 3 (-4) d = none := by cases d <;> decide
example (d : Bool) : elementIndex 3 3 d = none := by cases d <;> decide
example (d : Bool) : elementIndex 0 0 d = none := by cases d <;> decide

-- On the skipped branch no read executes. On the taken branch the first
-- trap stops the path before any effect of evaluating the second index.
def past : ReadStep := ⟨[],0,.literal 3,some 3,[]⟩
def nextCall : ReadStep := ⟨[],0,.call "next",some 2,[]⟩
def access : Guard := .flag (.path ⟨0,"xs",true,[past,nextCall],[],true,false⟩)
example (e : Context) (d : Bool) : access.run e d = stop .trap := by cases d <;> rfl
example (e : Context) (d : Bool) :
    (Guard.both (.atom []) access).run {e with test := fun _ => done false} d =
      done false := by rfl
example (e : Context) (d : Bool) :
    (Guard.either (.atom []) access).run {e with test := fun _ => done true} d =
      done true := by rfl

-- When a bound has an effect before trapping, its trace appears only once.
example (e : Context) (d : Bool) (s : World) :
    (readSteps {e with int := fun _ => ThorSemantics.bind (mark 42) (fun _ => stop .trap)}
      d false [] "xs" [nextCall,nextCall] s).2 = (mark 42 s).2 := by cases d <;> rfl

-- The address and value captures of a grouped expression have distinct
-- modes. Two occurrences share one slot and execute two operand reads.
def iv := IndexTerm.ref "i" true []
def jv := IndexTerm.ref "j" false []
def sum := IndexTerm.binary .plus iv jv
def twice := IndexTerm.binary .times iv (.literal 2)
def offset := IndexTerm.binary .minus twice (.literal 1)
def fetch (t : IndexTerm) (x : String) (r : Bool) : Words :=
  [toString ((t.slots [("a",true)]).idxOf (x,r))]
example : (IndexTerm.binary .plus sum iv).slots [("a",true)] =
    [("a",true),("i",true),("j",false)] := by decide
example : sum.tokens (fetch sum) = ["1","+","2"] := by decide
example : offset.tokens (fetch offset) = ["1","*","2","-","1"] := by decide
example : (IndexTerm.binary .times (.group sum) iv).tokens (fetch sum) =
    ["(","1","+","2",")","*","1"] := by decide
example : (IndexTerm.sign true (.constant "K" 2)).closed = some (-2) := by decide
example : (IndexTerm.binary .times iv (.literal 0)).closed = none := by decide
def lastIndex := IndexTerm.binary .minus (.constant "K" 1) (.literal 2)
example (e : Context) :
    ThorSemantics.bind (lastIndex.eval e false []) (fun j => done (elementIndex 3 j false)) =
      done (some 2) := by
  have pos : (ThorTranslation.widen 3 (-1)).toNat = 2 := by decide
  rw [folded_bound e lastIndex 3 (-1) (by decide) (by decide), pos]
-- Only a fixed length permits rewriting a closed negative subscript.
example : (ReadStep.mk [] 0 lastIndex (some 3) []).direct = some (-1) := by decide
example : (ReadStep.mk [] 0 lastIndex none []).direct = none := by decide
example : (ReadStep.mk [] 0 (.constant "K" 1) none []).direct = some 1 := by decide
example : (IndexTerm.binary .minus (.call "f") (.call "f")).closed = none := by decide

def marked (e : Context) : Context :=
  {e with int := fun xs =>
    if xs == ["i"] then ThorSemantics.bind (mark 1) fun _ => done 2
    else ThorSemantics.bind (mark 2) fun _ => done 3}

example (e : Context) (s : World) :
    (IndexTerm.binary .plus iv iv).eval (marked e) true [("i",true)] s =
      (done 4 ((mark 1 ((mark 1 s).2)).2)) := by rfl
example (e : Context) (s : World) :
    offset.eval (marked e) true [("i",true)] s = done 3 (mark 1 s).2 := by rfl
example (e : Context) (s : World) :
    sum.eval (marked e) true [("j",false),("i",true)] s =
      done 5 (mark 2 (mark 1 s).2).2 := by rfl
example (e : Context) (s : World) :
    sum.eval (marked e) true [("i",false),("j",false)] s = stop .rejected s := by rfl
example (e : Context) (s : World) :
    (IndexTerm.binary .plus iv (.literal 1)).eval
      {e with int := fun _ => done 9223372036854775807} true [("i",true)] s =
      done (-9223372036854775808) s := by rfl

namespace EvaluationOrder

-- A real monitor for arbitrary initial worlds. Each use records one event,
-- including a repeated read through the same capture slot.
def logValue (tag : Nat) (n : Int) : Action Int :=
  ThorSemantics.bind (mark tag) fun _ => done n

def observed (e : Context) : Context :=
  { e with
    label := fun name => if name == "first" then 1 else if name == "last" then 2 else 3
    int := fun ws => logValue
      (if ws.headD "" == "first" then 1 else if ws.headD "" == "last" then 2 else 3) 0
    callback := fun f => some (fun n => logValue
      (if f == "first" then 1 else if f == "last" then 2 else 3) (n+1)) }

example (e : Context) : IndexTerm.Monitor (observed e) := by
  have logs (tag : Nat) (v : Int) : IndexTerm.Observes (logValue tag v) [tag] := by
    intro s r t h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨[tag],[],rfl,rfl,by simp⟩
  constructor
  · intro x fs; exact logs _ _
  · intro f; exact logs _ _
  · intro f k h v; cases h; exact logs _ _

def calculation : IndexTerm :=
  .binary .plus (.invoke "outer" (.call "first")) (.binary .times (.call "last") (.call "last"))
example (e : Context) : calculation.events (observed e) = [1,3,2,2] := by rfl
example (e : Context) (w : World) :
    calculation.eval (observed e) true [] w = (.ok 1, {w with trace := w.trace ++ [1,3,2,2]}) := by
  simp [calculation, IndexTerm.eval, IndexTerm.closed, observed, logValue, ThorTranslation.capture,
    ThorSemantics.bind, done, mark]
  <;> rfl

-- The failing argument leaves its effects. Neither its caller nor the
-- right-hand operand can run, even with an arbitrary earlier event history.
example (e : Context) (w : World) (dst : Bool) :
    calculation.eval {observed e with
      int := fun _ => ThorSemantics.bind (mark 7) fun _ => stop .trap} dst [] w =
      (.error .trap, {w with trace := w.trace ++ [7]}) := by cases dst <;> rfl

def row : ReadStep := ⟨[],0,.call "first",some 1,[]⟩
def col : ReadStep := ⟨[],0,.call "last",some 1,[]⟩

-- Runtime and query calls are distinct. Only mutable places need an
-- address helper. The outer body must store the row before the column.
def twoDims (ref : Bool) (first : ReadStep := row) : ReadPath :=
  ⟨7,"a",ref,[{first with finish := 12},{col with finish := 18}],[],false,false⟩
def labels (p : ReadPath) := p.helpers.map fun h => h.words.headD ""
example : labels (twoDims false) =
    ["__access_7_12","__access_7_12_query","__access_7_18"] := by decide
example : labels (twoDims true) =
    ["__access_7_12","__access_7_12_query","__address_7_12","__access_7_18"] := by decide
def stores (p : ReadPath) : Words :=
  (p.helpers.flatMap fun h => h.words).filter fun t =>
    ["__access_7_base","first","last","__access_7_12","__access_7_12_query"].contains t
example : stores (twoDims false) =
    ["__access_7_12","first","__access_7_12_query","first",
     "__access_7_base","__access_7_12","last","__access_7_base","__access_7_base"] := by decide
example : stores (twoDims false {row with index := .literal 0}) =
    ["__access_7_base","last","__access_7_base","__access_7_base"] := by decide
example : stores ⟨7,"x",false,[{col with fields := ["a"]}],[],false,false⟩ =
    ["__access_7_base","last","__access_7_base","__access_7_base"] := by decide

-- An explicit return participates in certificate control accounting even
-- when the lowered operand uses helpers. Assignments and discards do not.
example (dst : Bool) :
    ThorCertificate.site dst 10 ⟨.rewrite,"value-read",["return","a","[","i","]",";"]⟩ =
      some ⟨.indexedReturn,10,1⟩ := by rfl
example : ThorCertificate.site true 10
    ⟨.rewrite,"value-read",["return","get","(","a",")",";"]⟩ = some ⟨.indexedReturn,10,1⟩ := by rfl
example (dst : Bool) : ThorCertificate.site dst 10
    ⟨.rewrite,"value-read",["_","=","a","[","i","]",";"]⟩ = none := by rfl
example (dst : Bool) : ThorCertificate.site dst 10
    ⟨.rewrite,"value-read",["v",":=","a","[","i","]",";"]⟩ = none := by rfl

def grid (fail : String) (e : Context) : Context :=
  { observed e with
    int := fun ws => logValue (if ws.headD "" == "first" then 1 else 2)
      (if ws.headD "" == fail then -2 else 0) }

example (e : Context) (w : World) (dst : Bool) :
    readSteps (grid "first" e) dst false [] "a" [row,col] w =
      (.error .trap, {w with trace := w.trace ++ [1]}) := by cases dst <;> rfl
example (e : Context) (w : World) (dst : Bool) :
    readSteps (grid "last" e) dst false [] "a" [row,col] w =
      (.error .trap, {w with trace := w.trace ++ [1,2]}) := by
  cases dst <;> change ((Except.error Stop.trap : Except Stop Int), {w with trace := (w.trace ++ [1]) ++ [2]}) = _ <;>
    simp [List.append_assoc]

def condition : Guard := .both (.either (.atom ["ready"]) access) (.atom ["finish"])
example (e : Context) (w : World) (dst : Bool) :
    condition.run {e with
      test := fun words => ThorSemantics.bind (mark (if words == ["ready"] then 1 else 2)) fun _ =>
        done true} dst w =
      (.ok true, {w with trace := w.trace ++ [1,2]}) := by
  change ((Except.ok true : Except Stop Bool), {w with trace := (w.trace ++ [1]) ++ [2]}) = _
  simp [List.append_assoc]
end EvaluationOrder

namespace Combined
open EvaluationOrder

-- Two independently computed places can refer to the same slot. Model
-- both writes, and distinguish the last value from an earlier snapshot.
example (w : World) :
    IndexedWrite.commit none [3,3] [5,7] w =
      (.ok (), {w with vars := (3,.num 7)::(3,.num 5)::w.vars}) := by rfl
example (w : World) :
    IndexedWrite.commit (some .plus) [3] [2] {w with vars := [(3,.num 30)]} =
      (.ok (), {w with vars := [(3,.num 32),(3,.num 30)]}) := by rfl

def target (x : ReadStep) : ReadPath := ⟨1,"a",true,[x],[],false,false⟩

-- An invalid later place cancels both values and every write. A failing
-- second value leaves the prior effects but neither destination changes.
example (e : Context) (w : World) (dst : Bool) :
    IndexedWrite.run ⟨[target row, target col],none,[.plain ["v"],.plain ["w"]]⟩
      (grid "last" e) dst w = (.error .trap, {w with trace := w.trace ++ [1,2]}) := by
  cases dst <;> change ((Except.error Stop.trap : Except Stop Unit), {w with trace := (w.trace ++ [1]) ++ [2]}) = _ <;>
    simp [List.append_assoc]

def zero : ReadStep := ⟨[],0,.literal 0,some 1,[]⟩
example (e : Context) (w : World) (dst : Bool) :
    IndexedWrite.run ⟨[target zero,target zero],none,[.plain ["first"],.path (target col)]⟩
      (grid "last" e) dst w = (.error .trap, {w with trace := w.trace ++ [1,2]}) := by
  cases dst <;> change ((Except.error Stop.trap : Except Stop Unit), {w with trace := (w.trace ++ [1]) ++ [2]}) = _ <;>
    simp [List.append_assoc]

def lookup : InnerIndex := ⟨"keys",true,1,2,7,[],false⟩
example (e : Context) (w : World) (dst : Bool) :
    IndexTerm.eval (grid "first" e) dst []
      (.binary .plus (.lookup lookup (.call "first")) (.call "last")) w =
      (.error .trap, {w with trace := w.trace ++ [1]}) := by cases dst <;> rfl
example (e : Context) (w : World) (dst : Bool) :
    IndexTerm.eval {e with heap := {e.heap with slot := fun _ => 3}} dst [] (.lookup lookup (.literal (-1)))
      {w with vars := [(3,.num 7)]} =
      (.ok 7, {w with vars := [(3,.num 7)]}) := by cases dst <;> rfl

-- Folding a closed inner index must not introduce another runtime
-- helper, or use the size of a surrounding array.
def folded : IndexTerm := .lookup {lookup with count := 2} (.literal (-1))
example : folded.spell true (fun _ _ => ["keys"]) = ["(","keys",")","[","1","]"] := by decide
example : folded.helpers.length = 0 := by decide
example : (IndexTerm.lookup lookup (.call "first")).helpers.length = 1 := by decide

def span (l h : Option Int) : Section :=
  let arg := fun x => {zero with index := .literal x, count := none}
  ⟨1,9,"a",true,some 3,l.map arg,h.map arg,none,false⟩
def view : View := ⟨⟨7,true⟩,4,3,true⟩
example (e : Context) (w : World) (dst : Bool) :
    (span (some 3) none).portion e dst view w = (.ok ⟨⟨7,false⟩,7,0,true⟩,w) := by cases dst <;> rfl
example (e : Context) (w : World) (dst : Bool) :
    (span none (some 0)).portion e dst view w = (.ok ⟨⟨7,false⟩,4,0,true⟩,w) := by cases dst <;> rfl
example (e : Context) (w : World) (dst : Bool) :
    (span (some (-2)) (some (-1))).portion e dst view w = (.ok ⟨⟨7,false⟩,5,1,true⟩,w) := by
  cases dst <;> rfl
example (e : Context) (w : World) (dst : Bool) :
    (span (some 2) (some 1)).portion e dst view w = (.error .trap,w) := by cases dst <;> rfl
example (e : Context) (w : World) (dst : Bool) :
    (span none (some 4)).portion e dst view w = (.error .trap,w) := by cases dst <;> rfl
example (e : Context) (w : World) (dst : Bool) :
    fixedPlace e dst "a" [{zero with count := some 3, index := .literal 3}] w =
      (.error .trap,w) := by cases dst <;> rfl
end Combined

namespace InstanceReads
-- One shared body, distinct instance slots. Keep the type of the element
-- and use the selected length even when a second array has the same name.
def localEnv (e : Context) : Context :=
  {e with heap := { e.heap with slot := fun k =>
    if k == "N" then 1 else if k == "a.0" then 2 else if k == "a.1" then 3 else 4 }}
def last : InstanceRead := ⟨10,16,"a","N",.literal 1,some "site",[],false⟩
def indexed : InstanceRead := { last with minusSite := none, operand := .ref "i" false [] }
def atSize (w : World) (n : Scalar) : World :=
  {w with vars := [(1,n),(2,.num 10),(3,.num 20),(4,.num 30)]}

example (e : Context) (w : World) (d : Bool) :
    last.run (localEnv e) d (atSize w (.num 1)) =
      (.error (.returned [.num 10]), atSize w (.num 1)) := by cases d <;> rfl
example (e : Context) (w : World) (d : Bool) :
    last.run (localEnv e) d (atSize w (.num 3)) =
      (.error (.returned [.num 30]), atSize w (.num 3)) := by cases d <;> rfl
example (e : Context) (w : World) (d : Bool) :
    last.run (localEnv e) d (atSize w (.num 0)) =
      (.error .trap, atSize w (.num 0)) := by cases d <;> rfl
example (e : Context) (w : World) (d : Bool) :
    last.run (localEnv e) d (atSize w (.num (-1))) =
      (.error .rejected, atSize w (.num (-1))) := by cases d <;> rfl
example (e : Context) (w : World) (d : Bool) :
    last.run (localEnv e) d (atSize w (.bit true)) =
      (.error .rejected, atSize w (.bit true)) := by cases d <;> rfl
example (e : Context) (w : World) (d : Bool) :
    last.run (localEnv e) d {w with vars := []} =
      (.error .rejected, {w with vars := []}) := by cases d <;> rfl
example (e : Context) (w : World) (d : Bool) :
    indexed.run {localEnv e with int := fun _ => done (-1)} d
      {w with vars := [(1,.num 2),(3,.bit true)]} =
      (.error (.returned [.bit true]), {w with vars := [(1,.num 2),(3,.bit true)]}) := by cases d <;> rfl
example (e : Context) (w : World) (d : Bool) :
    indexed.run {localEnv e with int := fun _ => done (-3)} d (atSize w (.num 2)) =
      (.error .trap, atSize w (.num 2)) := by cases d <;> rfl
example (e : Context) (w : World) (d : Bool) :
    indexed.run {localEnv e with int := fun _ => done 2} d (atSize w (.num 2)) =
      (.error .trap, atSize w (.num 2)) := by cases d <;> rfl
end InstanceReads
