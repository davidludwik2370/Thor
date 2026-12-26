import P3GeneralIndirect
namespace Production.Standard.General.Control
open PartC
set_option autoImplicit false
variable {α : Type} {p : Project α}

-- A declaration changes the environment only for the rest of its
-- block. The initializer runs first. The lexical environment contains
-- locations for mutable names. Delayed code captures those locations.
inductive Statement (env α : Type) where
  | execute (body : env → Term α)
  | later (body : env → Option Site → Term α)
  | introduce (init : env → Term α) (extendScope : env → List α → Nat → env)
  | scoped (init : env → Term α) (extendScope : env → List α → Nat → env)
      (cleanup : env → Option Site → Term α)

variable {env : Type}
def block (last : env → Term α) : List (Statement env α) → env → Term α
  | [],scope => last scope
  | .execute body::rest,scope => sequence (body scope) (block last rest scope)
  | .later body::rest,scope => .ensure (block last rest scope) (body scope)
  | .introduce init extendScope::rest,scope =>
    declare (init scope) (fun vs n => block last rest (extendScope scope vs n))
  | .scoped init extendScope release::rest,scope =>
    declare (init scope) fun vs n =>
      let next := extendScope scope vs n
      .ensure (block last rest next) (release next)

def returning (p : Site) (args : List (Term α)) : Term α :=
  .bind (ordered args) fun vs => .finish (.ret p vs)

-- Save the assigned values for the caller before unwinding. Defers
-- can still observe and update the named slots, but do not replace
-- the captured result list. This is a shallow value copy.
def saveResults (p : Site) (store : List α → Term α) (args : List (Term α)) : Term α :=
  .bind (ordered args) fun vs => sequence (store vs) (.finish (.ret p vs))

def bare (p : Site) (load : Term α) : Term α :=
  .bind load fun vs => .finish (.ret p vs)

def labelled (label : Site) (body : Term α) : Term α :=
  .handle body fun
    | .leave p l => if l = label then skip else .finish (.leave p l)
    | r => .finish r

-- Each guard and post expression sees the state at its point of use.
def whileDo (label : Site) (truth : List α → Bool) (test body post : Term α) : Term α :=
  .loop label (branch truth test body (.finish (.leave label label))) post

-- A statement switch searches in source order, saving the default
-- until no test matched. Fallthrough enters the *textually following*
-- arm without running any more tests. The resolver supplies the label
-- of this switch for a fall or a break.
structure Arm (α : Type) where
  test : Option (Term α)
  body : Term α

def chain (label : Site) : List (Arm α) → Term α
  | [] => skip -- Native fallthrough past the last statement arm exits the switch.
  | a::rest => .handle a.body fun
    | .fall p l => if l = label then chain label rest else .finish (.fall p l)
    | r => .finish r

def search (label : Site) (truth : List α → Bool) :
    List (Arm α) → Term α → Term α
  | [],fallback => fallback
  | a::rest,fallback =>
    let selectedArm := chain label (a::rest)
    match a.test with
    | none => search label truth rest selectedArm
    | some test => branch truth test selectedArm (search label truth rest fallback)

def switchOn (label : Site) (truth : List α → Bool) (subject : Term α)
    (arms : List α → List (Arm α)) (absent : Term α) : Term α :=
  .bind subject fun vs => labelled label (search label truth (arms vs) absent)

theorem lifo {a b : env → Option Site → Term α} {scope : env} {rest}
    {last : env → Term α} {h n xs r k j ys t l zs u i}
    (work : Runs p (block last rest scope) h n xs r k j)
    (second : Runs p (b scope r.place) k j ys (.normal []) t l)
    (first : Runs p (a scope r.place) t l zs (.normal []) u i) :
    Runs p (block last (.later a :: .later b :: rest) scope) h n ((xs ++ ys) ++ zs) r u i :=
  unwind (unwind work second) first

theorem savedBeforeExit {args h n xs groups k j ys t l pos zs u i}
    {store : List α → Term α} {delay : Option Site → Term α}
    (read : Arguments p args h n xs groups k j)
    (write : Runs p (store groups.flatten) k j ys (.normal []) t l)
    (cleanup : Runs p (delay (some pos)) t l zs (.normal []) u i) :
    Runs p (.ensure (saveResults pos store args) delay) h n ((xs ++ ys) ++ zs)
      (.ret pos groups.flatten) u i := by
  apply unwind _ cleanup
  apply bind read.done
  have run : Runs p (sequence (store groups.flatten) (.finish (.ret pos groups.flatten))) k j
      (ys ++ []) (.ret pos groups.flatten) t l := bind write (finish _ _ _)
  rwa [List.append_nil] at run

theorem bareBeforeExit {load h n xs vs k j pos ys u i}
    {delay : Option Site → Term α}
    (read : Runs p load h n xs (.normal vs) k j)
    (cleanup : Runs p (delay (some pos)) k j ys (.normal []) u i) :
    Runs p (.ensure (bare pos load) delay) h n (xs ++ ys) (.ret pos vs) u i := by
  apply unwind _ cleanup
  have run : Runs p (bare pos load) h n (xs ++ []) (.ret pos vs) k j :=
    bind read (finish _ _ _)
  rwa [List.append_nil] at run

theorem breakHere {label body post h n xs pos k j}
    (work : Runs p body h n xs (.leave pos label) k j) :
    Runs p (.loop label body post) h n xs (.normal []) k j := by
  intro fs
  have endLoop : Steps (Flow.motion p.machine) (config p k (.finish (.leave pos label))
      (.iteration label body post::fs) j) [] (config p k skip fs j) := by
    refine .cons (out := none) (silent _ ?_) (.nil _)
    simp [step,resume]
  have run := stepsTrans (work _) endLoop
  rw [List.append_nil] at run
  exact .cons (out := none) (silent _ rfl) run

theorem continueHere {label body post h n xs pos k j ys vs t l zs r u i}
    (work : Runs p body h n xs (.again pos label) k j)
    (advance : Runs p post k j ys (.normal vs) t l)
    (rest : Runs p (.loop label body post) t l zs r u i) :
    Runs p (.loop label body post) h n (xs ++ (ys ++ zs)) r u i := by
  intro fs
  have tail : Steps (Flow.motion p.machine)
      (config p t (values vs) (.thenDo (fun _ => .loop label body post)::fs) l)
      zs (config p u (.finish r) fs i) :=
    .cons (out := none) (silent _ rfl) (rest _)
  have cont : Steps (Flow.motion p.machine)
      (config p k (.finish (.again pos label)) (.iteration label body post::fs) j)
      (ys ++ zs) (config p u (.finish r) fs i) := by
    refine .cons (out := none) (silent _ ?_) (stepsTrans (advance _) tail)
    simp [step,resume]
  exact .cons (out := none) (silent _ rfl) (stepsTrans (work _) cont)

end Production.Standard.General.Control
