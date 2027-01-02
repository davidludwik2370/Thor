import ThorWorkspace

/- The witness is a list of *positions*, never supplied code or expressions.
   Byte decoding, parsing and the conversion to normalized token offsets
   happen at the host boundary. Recover the operands independently from
   each complete stream. Check both streams against the linked derivation
   and check the local law even if the two renderers share a mistake. -/
namespace ThorCertificate
open ThorLink ThorAccounting ThorWorkspace

inductive Rule where
  | pureFn | ordinary | tail | explicit | bare | cleanup
  | liftedProc | inlineProc | textSwitch | indexedReturn
  | barrier | choice | square | identity | forward | optional | text | clone
  deriving DecidableEq

structure Site where
  rule : Rule
  start : Nat
  count : Nat
  deriving DecidableEq

structure Witness where
  src : List Site
  dst : List Site
  deriving DecidableEq

-- A direct return checks the entire operand list. For a composed
-- operation the event checks the control transfer, while both complete
-- operand expansions must be those of the *same* linked body (expansions).
def result (i : Nat) (p : Part) : Site :=
  let xs := if p.words.head? == some "return" then p.words.drop 1 else p.words
  let rule := if xs.take 2 == ["#","runtime"] then Rule.barrier else
    if p.words.head? != some "return" then .tail else
    if p.words.length == 2 then .bare else .explicit
  ⟨rule, i, p.words.length - 1⟩

-- In a promoted return the emitted node is the block following the
-- generated defer, within the generated body. Do not assume a fixed
-- identifier width, argument count or token offset.
def promoted (xs : List String) : Nat :=
  let afterDefer := xs.idxOf "}" + 1
  afterDefer + (xs.drop afterDefer).idxOf "{"

def site (dst : Bool) (i : Nat) (p : Part) : Option Site :=
  match p.role with
  | "procedure" | "caller-heading" | "type-filter" | "access-heading" | "comparator-signature" =>
    some ⟨if p.words[2]? == some "fn" then .pureFn else .ordinary, i + 2, 1⟩
  | "register" => some ⟨.cleanup,i,1⟩
  | "named-return" => some ⟨.bare,i,1⟩
  -- Only the return form exits. Its operand becomes a helper call, so
  -- expansions checks the two complete paths against the same read plan.
  | "value-read" =>
    if p.words.head? == some "return" then some ⟨.indexedReturn,i,1⟩ else none
  | "return" | "implicit-return" | "formula" => some (result i p)
  | "statement" => if p.words.head? == some "return" then some (result i p) else none
  | "selector" => if dst then none else some ⟨.choice,i,1⟩
  | "switch-return" => some ⟨.choice,i,1⟩
  | "text-switch" => some ⟨.textSwitch, i + p.words.idxOf "switch", 1⟩
  | "scalar-square" | "scalar-identity" | "forward" =>
    some ⟨if p.role == "forward" then .forward else if p.role == "scalar-identity" then .identity else .square,
      if dst then i + promoted p.words else i, 1⟩
  | "slice-clone" => some ⟨.clone,i,1⟩
  | "optional-list" | "constant-text" =>
    if p.words.head? == some "return" then
      some ⟨if p.role == "optional-list" then .optional else .text,i,1⟩ else none
  | _ => none

-- A comparator default is nested in the source heading but generated
-- after the outer body. Pair in declaration order, separately from
-- lexical controls. An explicit override stays in the call on both sides.
-- Read the actual return operands, including any field selectors.
def callbackSites (dst lifted : Bool) (i : Nat) (p : Part) : List Site :=
  let fromDefault := !dst && p.role == "comparator-signature"
  let wanted := if lifted then fromDefault || (dst && p.role == "default-comparator")
                else p.role == "statement" && p.words.contains "proc" && p.words.contains "return"
  if !wanted then [] else
  -- The two typed heading shapes come from Comparator.heading / lift.
  -- The theorem below connects these offsets to both token renderings.
  let fn := if lifted then (if fromDefault then 16 else 2) else p.words.idxOf "proc"
  let ret := if lifted then (if fromDefault then 27 else 14) else p.words.idxOf "return"
  [⟨if lifted then .liftedProc else .inlineProc, i + fn, 1⟩,
   ⟨.explicit, i + ret, if lifted then 4 else (p.words.drop ret).idxOf ";"⟩]

def lexical (dst : Bool) (i : Nat) : Ledger → List Site
  | [] => []
  | p :: ps => (site dst i p).toList ++ callbackSites dst false i p ++
               lexical dst (i + p.words.length) ps

def lifts (dst : Bool) (i : Nat) : Ledger → List Site
  | [] => []
  | p :: ps => callbackSites dst true i p ++ lifts dst (i + p.words.length) ps

def sites (dst : Bool) (i : Nat) (parts : Ledger) :=
  lexical dst i parts ++ lifts dst i parts

theorem comparator_sites (c : ThorLibrary.Comparator) (s t : Nat) :
    let p : Part := ⟨.rewrite, "comparator-signature", [c.name,"::"] ++ c.heading false ++ ["{"]⟩
    callbackSites false true s p =
      [⟨.liftedProc,s + 16,1⟩,⟨.explicit,s + 27,4⟩] ∧
    callbackSites true true t c.lift =
      [⟨.liftedProc,t + 2,1⟩,⟨.explicit,t + 14,4⟩] ∧
    (p.words.drop 16).take 10 = c.signature false ∧
    (c.lift.words.drop 2).take 11 = c.signature true ∧
    (p.words.drop 27).take 4 = ["return", c.left, c.op, c.right] ∧
    (c.lift.words.drop 14).take 4 = ["return", c.left, c.op, c.right] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- The basic library's generic record helper expands once per visible name.
-- Its schema guards, representation checks and primitive operation remain
-- host obligations. Check the actual projections separately: a row must
-- test, read and write the same field. Keep the order and multiplicity.
structure FieldStep where
  guard : String
  dest : String
  left : String
  right : String
  deriving DecidableEq

def fieldPlan (names : List String) := names.map fun k => FieldStep.mk k k k k

def writeFields (present : String → Bool) (left right : String → α) (op : α → α → α)
    (steps : List FieldStep) : List (String × α) :=
  steps.filterMap fun row => if present row.guard then
    some (row.dest, op (left row.left) (right row.right)) else none

theorem field_operands {names : List String} {steps : List FieldStep}
    (ok : steps = fieldPlan names)
    (present : String → Bool) (left right : String → α) (op : α → α → α) :
    writeFields present left right op steps =
    (names.filter present).map fun k => (k, op (left k) (right k)) := by
  subst steps
  unfold writeFields fieldPlan
  induction names with
  | nil => rfl
  | cons k ks ih => cases h : present k <;> simp [h, ih]

theorem field_append {a b x y} (hx : x = fieldPlan a) (hy : y = fieldPlan b) :
    x ++ y = fieldPlan (a ++ b) := by
  simp [hx, hy, fieldPlan]

def expected (u : Bundle) : Witness :=
  ⟨sites false 0 (u.file.render false),sites true 0 (u.file.render true)⟩

structure Event where
  rule : Rule
  tokens : List String
  deriving DecidableEq

def read (stream : List String) (s : Site) : Event :=
  ⟨s.rule, (stream.drop s.start).take s.count⟩

def lower : Event → Event
  | ⟨.pureFn,_⟩ => ⟨.ordinary,["proc"]⟩
  | ⟨.tail,xs⟩ => ⟨.explicit,"return" :: xs⟩
  | ⟨.barrier,"return" :: "#" :: "runtime" :: xs⟩
  | ⟨.barrier,"#" :: "runtime" :: xs⟩ => ⟨.explicit,"return" :: xs⟩
  | ⟨.choice,["switch"]⟩ => ⟨.choice,["return"]⟩
  | ⟨.identity,_⟩ => ⟨.identity,["{"]⟩
  | ⟨.square,_⟩ => ⟨.square,["{"]⟩
  | ⟨.forward,_⟩ => ⟨.forward,["{"]⟩
  | e => e

def agrees (u : Bundle) (w : Witness) : Prop :=
  w.dst.map (read u.target) = (w.src.map (read u.source)).map lower

instance (u w) : Decidable (agrees u w) := by unfold agrees; infer_instance

def validate (us : List Bundle) (ws : List Witness) : Prop :=
  ws = us.map expected ∧ (us.zip ws).all (fun pair => decide (agrees pair.1 pair.2))

instance (us ws) : Decidable (validate us ws) := by unfold validate; infer_instance

-- No truncation by zip. Every file has exactly the required ordered sites
-- and every emitted event has the required rule and operand sequence.
theorem complete {us ws} (ok : validate us ws) :
    ws.length = us.length ∧
    ∀ p ∈ us.zip ws, p.2 = expected p.1 ∧ agrees p.1 p.2 := by
  obtain ⟨rfl,h⟩ := ok
  refine ⟨List.length_map _,fun p mem => ⟨?_,of_decide_eq_true (List.all_eq_true.mp h p mem)⟩⟩
  clear h
  induction us with
  | nil => simp at mem
  | cons u us ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.mem_cons] at mem
    rcases mem with rfl | m
    · rfl
    · exact ih m

-- Each projected site still requires *all* actual tokens on both sides.
-- In particular the arm order, slot, callback, argument and cleanup body
-- cannot be supplied by, or hidden behind, a control marker.
theorem expansions {us mode root ws} (link : Linked us mode root) (ok : validate us ws)
    {p} (mem : p ∈ us.zip ws) :
    p.2 = expected p.1 ∧
    text (p.1.file.render false) = p.1.source ∧ text (p.1.file.render true) = p.1.target := by
  have h := (entry us mode root link).1 p.1 (List.of_mem_zip mem).1
  exact ⟨((complete ok).2 p mem).1,h.2.2.2.1.2,h.2.2.2.2.2⟩

theorem preserve {a e s t us mode root ws}
    (layout : Checked a e s t us) (link : Linked us mode root) (ok : validate us ws) :
    ws.length = us.length ∧
    (∀ p ∈ us.zip ws, p.2 = expected p.1 ∧ agrees p.1 p.2) ∧
    (∀ r fuel d, execute (us.map Bundle.file) r true fuel d =
                  execute (us.map Bundle.file) r false fuel d) :=
  ⟨(complete ok).1,(complete ok).2,(ThorWorkspace.project layout link).2.2.2.2⟩

-- Even a self-consistent change of destination offsets or digest cannot
-- replace the operand words of an admitted implicit return.
theorem tail_operands {u w} (h : agrees u w) (i : Nat) (xs : List String)
    (src : (w.src.map (read u.source))[i]? = some ⟨.tail,xs⟩) :
    (w.dst.map (read u.target))[i]? = some ⟨.explicit,"return" :: xs⟩ := by
  rw [show w.dst.map (read u.target) = _ from h,List.getElem?_map,src]
  rfl

open ThorSemantics

-- Interpret a return at an observed control site. The shared integer
-- evaluator may produce arbitrary effects or stop. Named slots are read
-- by two distinct algorithms, snapshot on source and copies on target.
def exitAt (eval : List String → Action Int) (slot : String → Nat)
    (slots : ThorFlow.ResultSlots) (dst : Bool) : Option Event → Cmd
  | some ⟨.tail,xs⟩ => if dst then stop .rejected else ThorCore.ret (eval xs)
  | some ⟨.explicit,"return" :: xs⟩ => ThorCore.ret (eval xs)
  | some ⟨.bare,["return"]⟩ => ThorFlow.nativeExit slot slots dst
  | _ => stop .rejected

theorem tail_once {u w} (h : agrees u w) (i : Nat) (xs : List String)
    (src : (w.src.map (read u.source))[i]? = some ⟨.tail,xs⟩)
    (eval slot slots) (s : World) :
    exitAt eval slot slots true (w.dst.map (read u.target))[i]? s =
      match eval xs s with
      | (.ok n, t) => (.error (.returned [.num n]), t)
      | (.error e, t) => (.error e, t) := by
  rw [tail_operands h i xs src]
  simp only [exitAt,ThorCore.ret,ThorSemantics.bind,stop]
  rcases eval xs s with ⟨r,t⟩
  cases r <;> rfl

theorem named_cleanup {u w} (h : agrees u w) (i : Nat)
    (src : (w.src.map (read u.source))[i]? = some ⟨.bare,["return"]⟩)
    (eval slot slots) (s t : World) (vs : List Scalar) (cleanup : Cmd)
    (ready : ThorFlow.snapshot slot s slots = some vs) (ok : cleanup s = (.ok (),t)) :
    scope (exitAt eval slot slots true (w.dst.map (read u.target))[i]?) cleanup s =
      (.error (.returned vs),t) := by
  rw [show w.dst.map (read u.target) = _ from h,List.getElem?_map,src]
  exact ThorFlow.result_before_cleanup slot slots s t vs cleanup true ready ok

end ThorCertificate
