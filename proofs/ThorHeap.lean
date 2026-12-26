import ThorProgram
namespace ThorHeap
open ThorSemantics ThorAccounting VetGenerations
abbrev Words := List String

-- Append may reuse capacity or move. A borrow captures its own length
-- at creation, even if the backing allocation later grows in place.
structure Context where
  slot : String → Nat
  relocate : String → World → Bool
  output : List Int → Cmd
  formatted : String → String → List Int → Cmd

def view (x : Nat) : Action View :=
  ThorSemantics.bind (capture x true) fun v =>
    if v.header.owner then done v else
    fun s => match s.spans.lookup x with
      | some (base,size,writable) => (.ok {v with base, size, writable},s)
      | none => (.error .rejected,s)

def saveView (y : Nat) (v : View) : Cmd := fun s =>
  (.ok (), {s with heap := s.heap.put y v.header.loan, spans := (y,(v.base,v.size,v.writable))::s.spans})

def loan (x y : Nat) : Cmd := ThorSemantics.bind (view x) (saveView y)

def window (dst : Bool) (x y lo hi : Nat) : Cmd :=
  ThorSemantics.bind (view x) fun v =>
  let sub := if dst then
    ThorTranslation.nativeSlice v (ThorTranslation.widen v.size lo) (ThorTranslation.widen v.size hi)
    else project v lo hi
  ThorSemantics.bind sub (saveView y)

theorem window_preserved (x y lo hi : Nat) :
    window true x y lo hi = window false x y lo hi := by
  simp [window,ThorTranslation.slicing]

-- A view can be used as a buffer operand even when the generated program
-- holds private scalar temporaries. Header equality alone is insufficient:
-- a loan also reads the captured range and permission from the saved spans.
theorem view_sim (visible : List Nat) (x : Nat) :
    Sim (Agree visible) (view x) (view x) := by
  unfold view capture
  apply sim_bind
  · apply sim_bind
    · intro s t h
      simp only [requireHeader, h.2.1]
      split
      · exact ⟨rfl,h⟩
      · split <;> exact ⟨rfl,h⟩
    · intro header s t h
      simp only [contents, h.2.2.1]
      exact ⟨trivial,h⟩
  · intro v
    split
    · exact ThorTranslation.pure_action visible _
    · intro s t h
      simp only [h.2.2.2.1]
      split <;> exact ⟨rfl,h⟩

theorem save_sim (visible : List Nat) (y : Nat) (v : View) :
    Sim (Agree visible) (saveView y v) (saveView y v) := by
  intro s t h
  obtain ⟨events,heap,cells,spans,env⟩ := h
  exact ⟨rfl,events,congrArg (fun a : State => a.put y v.header.loan) heap,cells,
    congrArg (List.cons (y,v.base,v.size,v.writable)) spans,env⟩

theorem window_sim (visible : List Nat) (x y lo hi : Nat) :
    Sim (Agree visible) (window false x y lo hi) (window true x y lo hi) := by
  rw [window_preserved]
  unfold window
  apply sim_bind (view_sim visible x)
  intro v
  simp only [Bool.false_eq_true, ↓reduceIte, project]
  split
  · exact sim_bind (ThorTranslation.pure_action visible _) (save_sim visible y)
  · exact fun _ _ h => ⟨rfl,h⟩

theorem saved (y : Nat) (v : View) (s : World) (live : s.heap.alive v.header.root) :
    let t := (saveView y v s).2
    view y t = (.ok {v with header := v.header.loan},t) := by
  unfold State.alive at live
  simp [view,saveView,capture,requireHeader,State.get,State.put,Header.loan,State.alive,
    ThorSemantics.bind,VetOwnership.admit,live]

def handoff (x y : Nat) : Cmd :=
  ThorSemantics.bind (requireHeader x true) fun h s =>
    (.ok (), {s with heap := (s.heap.hide x).put y h})

theorem moved (x y : Nat) (s : World) (h : Header)
    (own : requireHeader x true s = (.ok h,s)) (distinct : x ≠ y) :
    let t := (handoff x y s).2
    t.heap.get y = some h ∧ t.heap.get x = none ∧ t.heap.live = s.heap.live := by
  simp [handoff,ThorSemantics.bind,own,State.get,State.hide,State.put,List.lookup,
    beq_eq_false_iff_ne.mpr distinct]
  exact fun _ _ _ h => Ne.symm h

-- Called only for a registered scoped slot. A handoff followed by
-- x = nil clears that binding. A stale non-nil header is still an error.
def cleanupSlot (x : Nat) : Cmd := fun s =>
  match s.heap.get x with
  | none => (.ok (), s)
  | some _ => release x s

theorem after_handoff (x y : Nat) (s : World) (h : Header)
    (own : requireHeader x true s = (.ok h,s)) (distinct : x ≠ y) :
    let t := (handoff x y s).2
    cleanupSlot x t = (.ok (),t) ∧ t.heap.get y = some h := by
  have facts := moved x y s h own distinct
  exact ⟨by simp [cleanupSlot,facts.2.1],facts.1⟩

theorem still_checks (x : Nat) (s : World) (h : Header)
    (bound : s.heap.get x = some h) : cleanupSlot x s = release x s := by
  simp [cleanupSlot,bound]

def grow (x : Nat) (n : Int) (moveIt : World → Bool) : Cmd :=
  fun s => seq (if moveIt s then transfer x x else done ())
    (ThorSemantics.bind (requireHeader x true) fun h t =>
      (.ok (),{t with cells := (h.root,contents t h ++ [n])::t.cells})) s

theorem relocated (x : Nat) (n : Int) (s : World) (h : Header)
    (own : requireHeader x true s = (.ok h,s)) (v : View) (alias : v.header.root = h.root)
    (i : Int) : (readAt v i (grow x n (fun _ => true) s).2).1 = .error .invalid := by
  have dead : ((transfer x x s).2.heap.alive v.header.root) = false := by
    have ⟨_,alive,whole⟩ := (admission ..).mp own
    have old := (move_expires_aliases s.heap h x (whole rfl) alive).1
    simp [transfer,ThorSemantics.bind,own,alias,old]
  have heap : (grow x n (fun _ => true) s).2.heap = (transfer x x s).2.heap := by
    simp only [grow,ite_true,seq,ThorSemantics.bind]
    cases t : transfer x x s with
    | mk r u =>
      cases r with
      | error => rfl
      | ok =>
        cases h : u.heap.get x with
        | none => simp [requireHeader,h]
        | some w =>
          cases a : VetOwnership.admit (u.heap.alive w.root) false true w.owner <;>
            simp [requireHeader,h,a]
  simp [readAt,locate,ThorSemantics.bind,heap,dead]

inductive Op where
  | fresh (x : String) (length : Nat) (dynamic : Bool)
  | borrow (x y : String)
  | windowed (x y : String) (lo hi : Nat)
  | give (x y : String)
  | append (x : String) (n : Int)
  | drop (x : String)
  | read (x : String) (i : Nat)
  | write (x : String) (i : Nat) (n : Int)
  | clone (x fn y : String)
  | temporary (start finish a b : Nat) (x left right : String)

def storage (_c : Context) : ThorStorage.Env :=
  ⟨fun _ _ => stop .rejected,fun _ _ => stop .rejected,done (),view⟩

def Op.run (e : Context) (dst : Bool) : Op → Cmd
  | .fresh x n _ => allocate (e.slot x) (List.replicate n 0)
  | .windowed x y lo hi => window dst (e.slot x) (e.slot y) lo hi
  | .borrow x y => loan (e.slot x) (e.slot y)
  | .give x y => handoff (e.slot x) (e.slot y)
  | .append x n => grow (e.slot x) n (e.relocate x)
  | .drop x => release (e.slot x)
  | .read x i => ThorSemantics.bind (view (e.slot x)) fun v =>
      ThorSemantics.bind (readAt v i) fun n => e.output [n]
  | .write x i n => ThorSemantics.bind (view (e.slot x)) fun v => writeAt v i n
  | .clone x _ y =>
    let src := ThorStorage.Source.clone (e.slot x) (e.slot y)
    if dst then ThorStorage.target (storage e) (ThorStorage.lower src)
    else ThorStorage.source (storage e) src
  | .temporary k _ _ _ x l r =>
    let z := e.slot ("__temp_" ++ toString k)
    let use := ThorSemantics.bind (ThorCore.integer (e.slot x)) fun n => e.formatted l r [n]
    seq (allocate z []) ((if dst then ThorStorage.deferred else scope) use (release z))

theorem preserve (e : Context) (op : Op) : op.run e true = op.run e false := by
  cases op <;> simp [Op.run,ThorStorage.lexical,window_preserved]
  exact ThorStorage.replay _ _ rfl _

def Op.tokens (dst : Bool) : Op → Words
  | .fresh x n dyn => [x,":=","make","(","["] ++ (if dyn then ["dynamic"] else []) ++
      ["]","int"] ++ (if dyn then [] else [",",toString n]) ++ [")",";"]
  | .windowed x y lo hi => [y,":=",x,"[",toString lo,":",toString hi,"]",";"]
  | .borrow x y => [y,":=",x,"[",":","]",";"]
  | .give x y => [y,":=",x,";",x,"=","nil",";"]
  | .append x n => ["append","(","&",x,","] ++ ThorProgram.number n ++ [")",";"]
  | .drop x => ["delete","(",x,")",";"]
  | .read x i => ["fmt",".","println","(",x,"[",toString i,"]",")",";"]
  | .write x i n => [x,"[",toString i,"]","="] ++ ThorProgram.number n ++ [";"]
  | .clone x f y => [y,":=",f,"(",x,")",";"]
  | .temporary k h _ _ x l r =>
    if dst then ["__fstring_expression_"++toString k++"_"++toString h,"(","&","(",x,")",")",";"]
    else ["fmt",".","println","(","f","\""++l++"{"++x++"}"++r++"\"",")",";"]

def scopedTokens (dst : Bool) (id : Nat) (x : String) (op : Op) : Ledger :=
  let a := "__scope_allocator_" ++ toString id
  if dst then
    [⟨.generated,"capture-allocator",[a++"_value",":=","context",".","allocator",";",a,":=","&",a++"_value",";"]⟩,
     ⟨.rewrite,"owner",op.tokens true⟩,
     ⟨.trusted,"release-final-slot",["defer","{","__scoped",".","cleanup","(","&",x,",",a,"^",")",";","}",";"]⟩]
  else [⟨.rewrite,"owner",[x,"~"] ++ (op.tokens false).drop 1⟩]


def quoteText (s : String) := "\"" ++ s ++ "\""

def support : Op → Ledger
  | .temporary k h a b _ l r =>
    let formatter := "__format_" ++ toString a ++ "_" ++ toString b ++ "_temporary"
    let buf := "__format_" ++ toString a ++ "_builder"
    let expr := "__fstring_expression_" ++ toString k ++ "_" ++ toString h
    let scopeName := "__fstrings_" ++ toString k
    [⟨.generated,"format-scope",[formatter,"::","proc","\"odin\"","(","__capture_0",":","$","__Capture_0",",","__fstring_scope",":",
   "^","__temporaries",".","Scope",")","->","string","{",buf,":","__format",".","Buffer","=","---",";",
   "__format",".","buffer_init","(","&",buf,")",";","defer","__format",".","buffer_destroy","(",
   "&",buf,")",";","__format",".","buffer_write_string","(","&",buf,",",quoteText l,")",";",
   "__owned_value_1",":=","(","__capture_0","^",")",";","__format",".","write_spec","(","&",buf,".",
   "builder",",","__owned_value_1",",","grouping","=","false",",","width","=","0",",","align","=",".",
   "Right",",","fill","=","' '",",","verb","=","'v'",",","precision","=","-","1",",","plus","=",
   "false",",","space","=","false",",","zero","=","false",",","alternate","=","false",")",";",
   "__format",".","buffer_write_string","(","&",buf,",",quoteText r,")",";","return","__format",".",
   "buffer_owned_text","(","&",buf,")",";","}",";",expr,"::","proc","\"odin\"","(","__capture_0",":",
   "$","__Capture_0",")","{",scopeName ++ "_entries",":","[","1","]","__temporaries",".","Entry",";",
   scopeName ++ "_scope",":","__temporaries",".","Scope","=","{","entries","=",
   scopeName ++ "_entries","[",":","]",";","}",";","__fstring_scope",":=","&",scopeName ++ "_scope",
   ";","defer","__temporaries",".","destroy","(","__fstring_scope",")",";","fmt",".","println","(",
   "__temporaries",".","capture","(","__fstring_scope",",",formatter,"(","__capture_0",",",
   "__fstring_scope",")",")",")",";","}",";"]⟩]
  | _ => []

end ThorHeap
