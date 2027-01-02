import HMixed

namespace Practical.Hardening.MixedChecks
open Practical.Hardening.Order Practical.Hardening.Mixed
set_option autoImplicit false

def target (n : Nat) : Target :=
  match n % 3 with
  | 0 => .ret
  | 1 => .br 0
  | _ => .cont 0

def operand (cut i v : Nat) : Expr :=
  .helper (.visit i (.choose (.lit (decide (cut = i)).toNat) (.leave i) (.lit v)))

def expression (n : Nat) : Expr :=
  let cut := n / 27 % 4
  let body := Expr.strict (.range false false)
    (operand cut 1 2) (operand cut 2 1) (operand cut 3 3)
  .helper (.choose (.lit (n/108)) (.helper body) (.lit 6))

def plan (n : Nat) : Plan :=
  let ds := [target (n/9),target (n/3),target n]
  collect (expression n) (fun i => ds[i-1]?.getD .ret) (fun _ => 0)

def trial (n : Nat) : Reply :=
  execute (plan n) (lower (expression n) .done) [] ⟨77,[]⟩

def report (s : State) (v ok site : Nat) : String :=
  let events := s.events.foldl (fun acc i => acc * 10 + i) 0
  s!"{events} {v} {ok} {site}"

def row (n : Nat) : String :=
  let reply := trial n
  match reply with
  | .normal [v] s => report (unwind [9] (note (unwind [8] (note s 4)) 7)) v 1 0
  | .early _ _ =>
    let scopes := fun d => if d = Target.ret then [9,8] else [8]
    match dispatch (plan n).table scopes reply with
    | some (f,t) =>
      match f.target with
      | .ret => report t t.cell f.error f.site
      | .br _ => report (unwind [9] (note t 7)) t.cell 1 f.site
      | .cont _ => report (unwind [9] (note (note t 5) 7)) t.cell 1 f.site
    | none => "unrouted"
  | _ => "malformed"

theorem skipped : row 95 = "4879 6 1 0" := by decide +kernel
theorem completed : row 113 = "1234879 1 1 0" := by decide +kernel
theorem returned : row 140 = "189 77 0 1" := by decide +kernel
theorem broke : row 167 = "12879 77 1 2" := by decide +kernel
theorem continued : row 194 = "1238579 77 1 3" := by decide +kernel
theorem sameChannel : row 189 = "12389 77 0 3" := by decide +kernel

def labels : Plan :=
  ⟨[.ret,.br 1,.cont 1,.br 2],fun i => if i = 3 then .ret else .br i,fun _ => 17⟩

theorem outer : decode labels.table (pack labels 2) = some ⟨.br 2,2,0⟩ := by decide +kernel
theorem payload : decode labels.table (pack labels 3) = some ⟨.ret,3,17⟩ := by decide +kernel
theorem wrongLabel : decode labels.table (pack labels 2) ≠ some ⟨.br 1,2,0⟩ := by decide +kernel
theorem wrongTable : decode labels.table.reverse (pack labels 2) ≠
    decode labels.table (pack labels 2) := by decide +kernel
theorem missingTag : decode labels.table ⟨5,3,17⟩ = none := by decide +kernel
theorem lostError : decode labels.table ⟨1,3,0⟩ ≠ decode labels.table (pack labels 3) := by decide +kernel
theorem wrongSource : decode labels.table ⟨1,4,17⟩ ≠ decode labels.table (pack labels 3) := by decide +kernel
theorem wrongScope : unwind [9,8] ⟨77,[1]⟩ ≠ unwind [8] ⟨77,[1]⟩ := by decide +kernel
theorem wrongOrder : unwind [9,8] ⟨77,[1]⟩ ≠ unwind [8,9] ⟨77,[1]⟩ := by decide +kernel

end Practical.Hardening.MixedChecks
