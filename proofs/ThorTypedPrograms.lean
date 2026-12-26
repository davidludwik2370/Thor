import ThorTypedStorage

namespace ThorTyped
namespace Flow

-- An operation region uses resolved identities. A call contains its
-- resolved body. This gives arbitrary finite nesting without a call graph
-- termination assumption. Scalar calls bind one result in their continuation.
inductive Stmt where
  | skip
  | panicAt (site : Site)
  | perform (x : Source.Expr)
  | assign (site : Site) (left right : List Source.Expr)
  | returnVal (x : Source.Expr)
  | jump (again : Bool) (label : Nat)
  | series (a b : Stmt)
  | branch (cond : Source.Expr) (yes no : Stmt)
  | loop (label : Nat) (cond : Source.Expr) (body post : Stmt)
  | deferAt (site : Site) (cleanup rest : Stmt)
  | heap (site : Site) (op : Storage.Op)
  | borrow (site : Site) (slot : Nat) (key : Key) (write : Bool) (body : Stmt)
  | call (site : Site) (name : Key) (params : List Key) (args : List Source.Expr)
      (body : Stmt) (result : Key) (rest : Stmt)

inductive Instr where
  | nop
  | abortAt (site : Site)
  | discard (x : Odin.Term)
  | batch (site : Site) (destinations operands : List Odin.Term)
  | snapshot (x : Odin.Term)
  | toPost (label : Nat)
  | leaveLoop (label : Nat)
  | block (first next : Instr)
  | test (cond : Odin.Term) (yes no : Instr)
  | header (label : Nat) (cond : Odin.Term) (post code : Instr)
  | protect (site : Site) (code handler : Instr)
  | mutate (site : Site) (op : Storage.Op)
  | pin (site : Site) (slot : Nat) (key : Key) (write : Bool) (region : Instr)
  | invoke (site : Site) (name : Key) (args : List Odin.Term) (params : List Key)
      (code : Instr) (result : Key) (next : Instr)

def compile (emit : Source.Expr → Odin.Term) : Stmt → Instr
  | .skip => .nop
  | .panicAt p => .abortAt p
  | .perform x => .discard (emit x)
  | .assign p ds xs => .batch p (ds.map emit) (xs.map emit)
  | .returnVal x => .snapshot (emit x)
  | .jump true l => .toPost l
  | .jump false l => .leaveLoop l
  | .series a b => .block (compile emit a) (compile emit b)
  | .branch g a b => .test (emit g) (compile emit a) (compile emit b)
  | .loop l g b j => .header l (emit g) (compile emit j) (compile emit b)
  | .deferAt p d r => .protect p (compile emit r) (compile emit d)
  | .heap p op => .mutate p op
  | .borrow p x k w b => .pin p x k w (compile emit b)
  | .call p n ks args b k r => .invoke p n (args.map emit) ks (compile emit b) k (compile emit r)

structure Scope where
  api : Interface
  labels : List Nat := []
  exits : Bool := true

def Scope.confined (h : Scope) := {h with labels := [], exits := false}
def Scope.push (h : Scope) (l : Nat) := {h with labels := l::h.labels}
def Scope.add (c : Config) (h : Scope) (k : Key) (t : TypeOf) : Scope :=
  {h with api := {h.api with params := ⟨k,t,layout c t,none⟩::h.api.params}}
def callee (c : Config) (h : Scope) (k : Key) (ks : List Key) : Scope :=
  {api := {h.api with entry := k, result := .int, resultLayout := layout c .int, params := ks.map fun name => ⟨name,.int,layout c .int,none⟩}}

-- Structural return coverage for a word-valued call. A loop may execute
-- zero times. Neither a cleanup nor a nested call returns for its parent.
def returns : Stmt → Bool
  | .returnVal _ | .panicAt _ => true
  | .series a b => returns a || returns b
  | .branch _ a b => returns a && returns b
  | .borrow _ _ _ _ r | .call _ _ _ _ _ _ r | .deferAt _ _ r => returns r
  | _ => false

def delivers : Instr → Bool
  | .snapshot _ | .abortAt _ => true
  | .block a b => delivers a || delivers b
  | .test _ a b => delivers a && delivers b
  | .pin _ _ _ _ r | .invoke _ _ _ _ _ _ r | .protect _ r _ => delivers r
  | _ => false

def operand (c : Config) (h : Scope) (t : TypeOf) (e : Source.Expr) :=
  Source.infer c h.api e == some t && (h.exits || Contexts.localS e)

def reg (c : Config) (h : Scope) (t : TypeOf) (e : Odin.Term) :=
  Odin.infer c h.api e == some t && (h.exits || Contexts.localT e)

def check (c : Config) (h : Scope) : Stmt → Bool
  | .skip => true
  | .panicAt p => p.ok
  | .perform x => operand c h .unit x
  | .assign p ds xs => p.ok && !ds.isEmpty && ds.length == xs.length &&
    ds.all (operand c h .place) && xs.all (operand c h .int)
  | .returnVal x => h.exits && operand c h h.api.result x
  | .jump _ l => h.labels.contains l
  | .series a b => check c h a && check c h b
  | .branch g a b => operand c h .flag g && check c h a && check c h b
  | .loop l g b j => !(h.labels.contains l) && operand c h .flag g &&
    check c (h.push l) b && check c h.confined j
  | .deferAt p d r => p.ok && check c h.confined d && check c h r
  | .heap p op => p.ok && h.api.effects.writes && Storage.ok c op
  | .borrow p _ k w b =>
    let scope := h.add c k (.view w)
    p.ok && scope.api.ok c && check c scope b
  | .call p n ks args b k r =>
    let f := callee c h n ks
    let scope := h.add c k .int
    p.ok && h.api.effects.calls && ks.length == args.length && args.all (operand c h .int) &&
    f.api.ok c && check c f b && returns b && scope.api.ok c && check c scope r

def inspect (c : Config) (h : Scope) : Instr → Bool
  | .nop => true
  | .abortAt p => p.ok
  | .discard x => reg c h .unit x
  | .batch p ds xs => p.ok && !ds.isEmpty && ds.length == xs.length &&
    ds.all (reg c h .place) && xs.all (reg c h .int)
  | .snapshot x => h.exits && reg c h h.api.result x
  | .toPost l | .leaveLoop l => h.labels.contains l
  | .block a b => inspect c h a && inspect c h b
  | .test g a b => reg c h .flag g && inspect c h a && inspect c h b
  | .header l g j b => !(h.labels.contains l) && reg c h .flag g &&
    inspect c (h.push l) b && inspect c h.confined j
  | .protect p r d => p.ok && inspect c h.confined d && inspect c h r
  | .mutate p op => p.ok && h.api.effects.writes && Storage.ok c op
  | .pin p _ k w b =>
    let scope := h.add c k (.view w)
    p.ok && scope.api.ok c && inspect c scope b
  | .invoke p n args ks b k r =>
    let f := callee c h n ks
    let scope := h.add c k .int
    p.ok && h.api.effects.calls && ks.length == args.length && args.all (reg c h .int) &&
    f.api.ok c && inspect c f b && delivers b && scope.api.ok c && inspect c scope r

variable {c : Config} {emit : Source.Expr → Odin.Term}

theorem coverage (f : Source.Expr → Odin.Term) (b : Stmt) : delivers (compile f b) = returns b := by
  induction b <;> try simp only [compile,delivers,returns, *]
  case jump j _ => cases j <;> rfl

theorem checked (law : Contexts.Linked c emit) (h : Scope) (b : Stmt) :
    inspect c h (compile emit b) = check c h b := by
  have expr (scope : Scope) (t : TypeOf) (e : Source.Expr) :
      reg c scope t (emit e) = operand c scope t e := by
    simp only [operand,reg,law.types,law.exits]
  have many (scope : Scope) (t : TypeOf) (es : List Source.Expr) :
      (es.map emit).all (reg c scope t) = es.all (operand c scope t) := by
    induction es <;> simp_all only [List.map_cons,List.all_cons,List.map_nil,List.all_nil]
  induction b generalizing h with
  | jump j => cases j <;> rfl
  | _ => simp only [compile,inspect,check,coverage,List.length_map,List.isEmpty_map, *]

end Flow
end ThorTyped
