import P3Storage

/- Execution after typing. Code is a tree of suspended actions, not a
   flattened list of sites. Recursion goes through the program table.
   Closures capture evaluated operands and lexical addresses, not a
   snapshot of the mutable heap. Only administrative frames are silent. -/
namespace Production
namespace Eval
open PartC
set_option autoImplicit false

abbrev Values := List Value
abbrev Label := Site

inductive Exit where
  | normal (values : Values)
  | ret (whereAt : Site) (values : Values)
  | leave (whereAt target : Site)
  | again (whereAt target : Site)
  | fall (whereAt target : Site)
  deriving DecidableEq

def Exit.place : Exit → Option Site
  | .normal _ => none
  | .ret p _ | .leave p _ | .again p _ | .fall p _ => some p

-- Local effects that may depend on the current heap. Failure is not a
-- return, so in particular it cannot activate any pending cleanup.
inductive Primitive where
  | resume (values : Values) (after : Heap) (visible : Option Effect)
  | stop (reason : Stop) (after : Heap)

inductive Code where
  | finish (result : Exit)
  | step (action : Heap → Primitive)
  | bind (left : Code) (next : Values → Code)
  | cleanup (rest : Code) (delayed : Option Site → Code)
  | labelled (target : Label) (body : Code)
  | loop (target : Label) (body post : Code)
  | dispatch (callee : Callee) (site : Site) (args : Values)
  | choose (first : Code) (other : Nat → Code)

abbrev Body := Site → Values → Code
abbrev Table := Callee → Option Body

inductive Frame where
  | thenDo (next : Values → Code)
  | protect (delayed : Option Site → Code)
  | restore (saved : Exit)
  | block (target : Label)
  | iteration (target : Label) (body post : Code)
  | caller (site : Site)

structure State where
  heap : Heap
  code : Code
  todo : List Frame

abbrev Action := Tick State

def go (h : Heap) (c : Code) (stack : List Frame) : Action :=
  .advance none ⟨h,c,stack⟩

def leave (h : Heap) (result : Exit) (stack : List Frame) : Action :=
  go h (.finish result) stack

def abort (h : Heap) (s : String) : Action := .halt (.failed s) h.shared

def propagate (h : Heap) (out : Exit) (stack : List Frame) : Action :=
  match stack with
  | [] =>
    match out with
    | .normal vs | .ret _ vs => .halt (.returned vs) h.shared
    | _ => abort h "unhandled jump"
  | f :: fs =>
    let pass := leave h out fs
    match f with
    | .thenDo k =>
      match out with
      | .normal vs => go h (k vs) fs
      | _ => pass
    | .protect delayed => go h (delayed out.place) (.restore out :: fs)
    | .restore old =>
      match out with
      | .normal _ => leave h old fs
      | _ => pass
    | .block target =>
      match out with
      | .leave _ t => if t = target then leave h (.normal []) fs else pass
      | _ => pass
    | .iteration target body post =>
      let more := go h post (.thenDo (fun _ => .loop target body post) :: fs)
      match out with
      | .normal _ => more
      | .again _ t => if t = target then more else pass
      | .leave _ t => if t = target then leave h (.normal []) fs else pass
      | _ => pass
    | .caller _ =>
      match out with
      | .ret _ vs => leave h (.normal vs) fs
      | .normal _ => pass
      | _ => abort h "jump across a call"

def tick (table : Table) (choice : Nat) (q : State) : Action :=
  let h := q.heap
  let stack := q.todo
  match q.code with
  | .finish v => propagate h v stack
  | .step op =>
    match op h with
    | .resume vs h' event => .advance event ⟨h',.finish (.normal vs),stack⟩
    | .stop why h' => .halt why h'.shared
  | .bind a k => go h a (.thenDo k :: stack)
  | .cleanup a d => go h a (.protect d :: stack)
  | .labelled label a => go h a (.block label :: stack)
  | .loop label body post => go h body (.iteration label body post :: stack)
  | .dispatch name site args =>
    match table name with
    | some body => go h (body site args) (.caller site :: stack)
    | none => abort h "absent call target"
  | .choose first rest =>
    match choice with
    | 0 => go h first stack
    | n+1 => go h (rest n) stack

def motion (table : Table) : Dynamics State := fun q result => ∃ n, tick table n q = result

def pureValues (vs : Values) : Code := .finish (.normal vs)
def nop := pureValues []
def trap (atSite : Site) (why : String) : Code := .step fun h => .stop (.trapped atSite why) h

def ordered : List Code → Code
  | [] => nop
  | a::as => .bind a fun xs => .bind (ordered as) fun ys => pureValues (xs ++ ys)

def decideArm (test : Values → Bool) (guard yes no : Code) : Code :=
  .bind guard fun vs => if test vs then yes else no

def seq (x y : Code) : Code := .bind x fun _ => y

-- Apply in order of registration, so the last registered action is
-- innermost. Code constructing these nodes does so only upon reaching
-- a declaration. An unexecuted site does not register.
def protectedBy : List (Option Site → Code) → Code → Code
  | [], body => body
  | d::ds, body => .cleanup (protectedBy ds body) d

def RunsTo (table : Table) (c : Code) (h : Heap) (es : List Effect) (r : Exit) (k : Heap) :=
  ∀ rest, Steps (motion table) ⟨h,c,rest⟩ es ⟨k,.finish r,rest⟩

theorem valueRun (table h vs) : RunsTo table (pureValues vs) h [] (.normal vs) h :=
  fun _ => .nil _

theorem bindRun {table a h xs vs k b ys out t}
    (start : RunsTo table a h xs (.normal vs) k) (tail : RunsTo table (b vs) k ys out t) :
    RunsTo table (.bind a b) h (xs ++ ys) out t := by
  intro rest
  have s : Steps (motion table) ⟨k,.finish (.normal vs),.thenDo b::rest⟩ ys
      ⟨t,.finish out,rest⟩ := .cons (out := none) ⟨0,rfl⟩ (tail rest)
  exact .cons (out := none) ⟨0,rfl⟩ (stepsTrans (start _) s)

theorem skips {table a h xs vs k test yes no ys out t}
    (start : RunsTo table a h xs (.normal vs) k) (skip : test vs = false)
    (tail : RunsTo table no k ys out t) :
    RunsTo table (decideArm test a yes no) h (xs ++ ys) out t := by
  apply bindRun start
  simpa [skip] using tail

theorem cleanRun {table body h xs out k d ys vs t}
    (main : RunsTo table body h xs out k)
    (cleanup : RunsTo table (d out.place) k ys (.normal vs) t) :
    RunsTo table (.cleanup body d) h (xs ++ ys) out t := by
  intro rest
  have last : Steps (motion table) ⟨t,.finish (.normal vs),.restore out::rest⟩ []
      ⟨t,.finish out,rest⟩ := .cons (out := none) ⟨0,rfl⟩ (.nil _)
  have tail := stepsTrans (cleanup _) last
  rw [List.append_nil] at tail
  have s : Steps (motion table) ⟨k,.finish out,.protect d::rest⟩ ys
      ⟨t,.finish out,rest⟩ := .cons (out := none) ⟨0,rfl⟩ tail
  exact .cons (out := none) ⟨0,rfl⟩ (stepsTrans (main _) s)

theorem nestedCleanup {table body h xs out k d e ys zs u t}
    (main : RunsTo table body h xs out k)
    (inner : RunsTo table (e out.place) k ys (.normal []) u)
    (outer : RunsTo table (d out.place) u zs (.normal []) t) :
    RunsTo table (protectedBy [d,e] body) h ((xs ++ ys) ++ zs) out t :=
  cleanRun (cleanRun main inner) outer

theorem noUnwindOnTrap (table n h p why rest) :
    tick table n ⟨h,trap p why,rest⟩ = .halt (.trapped p why) h.shared := rfl

theorem returnSkips (table n h site vs k rest) :
    tick table n ⟨h,.finish (.ret site vs), .thenDo k::rest⟩ =
      leave h (.ret site vs) rest := rfl

theorem realCall {table : Table} {callee body} (resolved : table callee = some body)
    (n h site args rest) :
    tick table n ⟨h,.dispatch callee site args,rest⟩ =
      go h (body site args) (.caller site :: rest) := by simp [tick,resolved]

end Eval
end Production
