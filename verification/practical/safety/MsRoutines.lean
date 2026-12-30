import MsMirror

namespace Practical.Memory.Routines
open PartC Production Production.Standard Flow Vetting
open Practical.Cleanup Program Cases Practical.Memory.Mirror
set_option autoImplicit false

-- Project the resolved operations for the other product families into
-- the same machine. Neither a verdict nor the predicted answer is an input.
def x := Place.local 4
def saved := Place.local 5
def owner (n : Nat) := if n == 0 then a else b
def pair := [alloc a 11,alloc b 21]
def swap (p q : Place) := Action.bind [some p,some q] [q,p]
def endRead (drop : Nat) (src : Place) :=
  [free (owner drop),touch src,free (owner (1-drop))]
def check (cs : List Cmd) := Mirror.measure 1600 (beginAt empty {} (seq cs)) none

def elements (shared offset edit choose drop : Nat) (flag : Bool) :=
  let initial := [bind x a,bind y b,bind saved x]
  let snapshot := if shared == 1 then [] else [bind (.row 0 0) x,bind (.row 0 1) y]
  let change : Cmd := match edit with
    | 0 => bind x y
    | 1 => .action (swap x y)
    | _ => borrow x y 1
  let select : Place := match choose with
    | 0 => if shared == 1 then x else .row 0 0
    | 1 => x
    | 2 => saved
    | _ => if shared == 1 then y else .row 0 1
  check (pair ++ initial ++ snapshot ++ [if flag then change else .skip,
    free (owner drop),.action (.read select offset 1),free (owner (1-drop))])

def loop (n action drop prior : Nat) (flag : Bool) :=
  let change : Cmd := if action == 2 then .register (swap x y) else .action (swap x y)
  let bodies : List Cmd := (List.range n).map fun i =>
    if action < 2 && flag && i == 0 then
      if action == 1 then .jump (.stop 0) else .skip
    else if action ≥ 2 && !flag && i == 1 then .skip
    else .scope change
  check (pair ++ [borrow x a 1,borrow y b 1,bind saved x,
    .loop 0 (seq (bodies ++ [.jump (.stop 0)])) .trap] ++
    endRead drop (if prior == 1 then saved else x))

def compose (offset swapNames drop : Nat) (flag : Bool) :=
  check (pair ++ [borrow x a offset,if flag then borrow x b offset else .skip,
    if swapNames == 1 && flag then .action (swap a b) else .skip] ++ endRead drop x)

def exits (drop flip control timing : Nat) (flag : Bool) :=
  let read := Order.Code.register (Action.read (if timing == 3 then saved else x) 0 1)
  let release := later (owner drop)
  let regs := match timing with
    | 0 => [release,read]
    | 2 => [release]
    | _ => [read,release]
  let arm := if flag != (flip == 1) then borrow x b 1 else .skip
  let body := seq (regs ++ [arm,if timing == 2 then touch x else .skip,
    if control < 2 then .jump .returning else if control == 3 then .jump (.again 0) else .skip])
  let block : Cmd := match control with
    | 0 => .scope body
    | 1 => .switch 0 body
    | 2 => .scope body
    | _ => .loop 0 body (.jump (.stop 1))
  let cmd := if control == 3 then Order.Code.switch 1 block else block
  let result := check (pair ++ [borrow x a 1,bind saved x,later (owner (1-drop)),cmd])
  -- Returning the scalar before unwinding freezes zero. The delayed
  -- observation must still have run successfully.
  match result with
  | .success n => Mirror.Result.success (if control < 2 && timing != 2 then 0 else n)
  | e => e

def special (order release which off : Nat) (flag : Bool) :=
  let extra := Place.local 6
  check (pair ++ [alloc extra 17,borrow x (if flag == (which == 0) then a else b) off,
    if order == 0 then touch extra else .skip,
    if release < 2 then free (owner release) else .skip,touch x,
    if order == 1 then touch extra else .skip,
    if release == 2 then free b else .skip,free extra,free (if release == 0 then b else a)])

def pressure (count drop conditional : Nat) (flag : Bool) :=
  let tmp := Place.local 6
  let step := seq [alloc tmp 42,if conditional == 1 then .flag 0 true (free tmp) .skip else free tmp]
  check (pair ++ [borrow x (if flag then b else a) 1,.action (.mark 0 true)] ++
    List.replicate count step ++ endRead drop x)

theorem clean {cs n} (yes : check cs = .success n) :
    Cut.walk Fragment.choices (fun _ => False) 1600 (beginAt empty {} (seq cs)) :=
  Mirror.covered yes

end Practical.Memory.Routines
