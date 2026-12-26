import ThorTypedPrograms

/- Each transition either enters a child or leaves one with its actual
   signal and state. No resource counter is part of language execution. -/
namespace ThorTyped
namespace Flow

inductive Signal where
  | result (r : Result)
  | jump (again : Bool) (label : Nat)

def ordinary : Signal → Bool
  | .result (.normal _) | .result (.returned _) | .jump .. => true
  | _ => false

def next := Signal.result (.normal .unit)
def broken := Signal.result (.stopped ⟨0,0,0⟩ .malformed)

inductive Phase (P : Type) where
  | exec (code : P) (env : Input)
  | out (why : Signal)

inductive Frame (P : Type) where
  | thenDo (b : P) (i : Input)
  | loop (l : Nat) (post again : P) (i : Input)
  | handler (p : Site) (d : P) (i : Input)
  | restore (pending : Signal)
  | caller (p : Site) (name dest : Key) (rest : P) (i : Input)

structure Cursor (P : Type) where
  pc : Phase P
  stack : List (Frame P)
  state : State

variable {P : Type}

def fired (p : Site) (s : State) := {s with events := s.events ++ [Event.cleanup p]}

def resumed (p : Site) (name dest : Key) (k : P) (i : Input) (r : Signal)
    (fs : List (Frame P)) (s : State) : Cursor P :=
  match r with
  | .result (.returned (.num n)) =>
    ⟨.exec k {i with args := (dest,.num n)::i.args}, fs,
      {s with events := s.events ++ [.leave p name (some n)]}⟩
  | _ => ⟨.out broken,fs,s⟩

-- Lexical registration wraps the remaining scope, never its prefix.
def leave (r : Signal) (fs : List (Frame P)) (s : State) : Cursor P :=
  if !ordinary r then ⟨.out r,[],s⟩ else
  match fs with
  | [] => ⟨.out r,[],s⟩
  | f::tail =>
    match f with
    | .thenDo b i => match r with
      | .result (.normal _) => ⟨.exec b i,tail,s⟩
      | _ => ⟨.out r,tail,s⟩
    | .loop l post again i =>
      let resume := Cursor.mk (.exec post i) (.thenDo again i :: tail) s
      match r with
      | .result (.normal _) => resume
      | .jump j target =>
        if target = l then if j then resume else ⟨.out next,tail,s⟩
        else ⟨.out r,tail,s⟩
      | _ => ⟨.out r,tail,s⟩
    | .handler p d i => ⟨.exec d i,.restore r::tail,fired p s⟩
    | .restore pending => match r with
      | .result (.normal _) => ⟨.out pending,tail,s⟩
      | _ => ⟨.out r,tail,s⟩
    | .caller p name dest k i => resumed p name dest k i r tail s

-- The target routes a pending result through the installed continuation.
def pop (r : Signal) (fs : List (Frame P)) (s : State) : Cursor P :=
  let stop : Cursor P := ⟨.out r,[],s⟩
  match fs with
  | [] => stop
  | f::tail =>
    if ordinary r then
      let pass : Cursor P := ⟨.out r,tail,s⟩
      match f with
      | .handler p d i => ⟨.exec d i,.restore r::tail,fired p s⟩
      | .loop l post again i =>
        let latch : Cursor P := ⟨.exec post i,.thenDo again i :: tail,s⟩
        match r with
        | .jump true k => if l = k then latch else pass
        | .jump false k => if l = k then ⟨.out next,tail,s⟩ else pass
        | .result (.normal _) => latch
        | _ => pass
      | .thenDo b i => match r with
        | .result (.normal _) => ⟨.exec b i,tail,s⟩
        | _ => pass
      | .restore old => match r with
        | .result (.normal _) => ⟨.out old,tail,s⟩
        | _ => pass
      | .caller p name dest k i => resumed p name dest k i r tail s
    else stop

def outcome (fs : List (Frame P)) (o : Observation) : Cursor P :=
  ⟨.out (.result o.result),fs,o.state⟩

def ret (fs : List (Frame P)) (o : Observation) : Cursor P :=
  match o.result with
  | .normal v => ⟨.out (.result (.returned v)),fs,o.state⟩
  | _ => outcome fs o

def branch (i : Input) (fs : List (Frame P)) (a b : P) (o : Observation) : Cursor P :=
  match o.result with
  | .normal (.bit x) => ⟨.exec (if x then a else b) i,fs,o.state⟩
  | .normal _ => ⟨.out broken,fs,o.state⟩
  | _ => outcome fs o

def guardLoop (i : Input) (fs : List (Frame P)) (l : Nat) (b post loop : P)
    (o : Observation) : Cursor P :=
  match o.result with
  | .normal (.bit true) => ⟨.exec b i,.loop l post loop i::fs,o.state⟩
  | .normal (.bit false) => ⟨.out next,fs,o.state⟩
  | .normal _ => ⟨.out broken,fs,o.state⟩
  | _ => outcome fs o

def pin (p : Site) (x : Nat) (k : Key) (write : Bool) (b : P) (i : Input)
    (fs : List (Frame P)) (s : State) : Cursor P :=
  match Storage.reborrow s.memory x write with
  | none => outcome fs (Storage.denied p s)
  | some v => ⟨.exec b {i with args := (k,.slice v)::i.args},fs,s⟩

def words (xs : List Value) := xs.mapM fun
  | .num n => some n
  | _ => none

def enter (p : Site) (name : Key) (params : List Key) (body : P) (dest : Key)
    (rest : P) (i : Input) (fs : List (Frame P)) (xs : List Value) (s : State) : Cursor P :=
  match words xs with
  | none => ⟨.out broken,fs,s⟩
  | some ns =>
    if params.length = xs.length then
      ⟨.exec body {i with args := params.zip xs},.caller p name dest rest i::fs,
        {s with events := s.events ++ [.enter p name ns]}⟩
    else ⟨.out broken,fs,s⟩

def source (c : Config) (policy : Storage.Policy) (m : Cursor Stmt) : Cursor Stmt :=
  let fs := m.stack
  let s := m.state
  match m.pc with
  | .out r => leave r fs s
  | .exec b i =>
    let ev := Source.eval c i
    match b with
    | .panicAt p => outcome fs (failAt p .panic s)
    | .skip => ⟨.out next,fs,s⟩
    | .perform e => outcome fs (ev e s)
    | .assign p ds xs =>
      if ds.length = xs.length then outcome fs (Batch.parallel p (ds.map ev) (xs.map ev) s)
      else ⟨.out broken,fs,s⟩
    | .returnVal x => ret fs (ev x s)
    | .jump j l => ⟨.out (.jump j l),fs,s⟩
    | .series a b => ⟨.exec a i,.thenDo b i :: fs,s⟩
    | .branch g a b => branch i fs a b (ev g s)
    | .loop l g a post => guardLoop i fs l a post b (ev g s)
    | .deferAt p d rest => ⟨.exec rest i,.handler p d i::fs,s⟩
    | .heap p op => outcome fs (Storage.run c policy p op s)
    | .borrow p x k w a => pin p x k w a i fs s
    | .call p n ks args a k r =>
      Batch.collect (args.map ev) (fun why t => ⟨.out (.result why),fs,t⟩)
        (enter p n ks a k r i fs) s

def targetStep (c : Config) (policy : Storage.Policy) (m : Cursor Instr) : Cursor Instr :=
  let fs := m.stack
  let s := m.state
  match m.pc with
  | .out r => pop r fs s
  | .exec code i =>
    let ev := Odin.eval c i
    match code with
    | .abortAt p => ⟨.out (.result (.stopped p .panic)),fs,s⟩
    | .nop => ⟨.out next,fs,s⟩
    | .discard x => outcome fs (ev x s)
    | .batch p ds xs =>
      if ds.length = xs.length then outcome fs (Batch.emit p (ds.map ev) (xs.map ev) s)
      else ⟨.out broken,fs,s⟩
    | .snapshot x => ret fs (ev x s)
    | .toPost l => ⟨.out (.jump true l),fs,s⟩
    | .leaveLoop l => ⟨.out (.jump false l),fs,s⟩
    | .block a b => ⟨.exec a i,.thenDo b i::fs,s⟩
    | .test g a b => branch i fs a b (ev g s)
    | .header l g post b => guardLoop i fs l b post code (ev g s)
    | .protect p r d => ⟨.exec r i,.handler p d i::fs,s⟩
    | .mutate p op => outcome fs (Storage.execute c policy p op s)
    | .pin p x k w a => pin p x k w a i fs s
    | .invoke p n args ks a k r =>
      Batch.save (fun why t => ⟨.out (.result why),fs,t⟩) (args.map ev)
        (enter p n ks a k r i fs) s

end Flow
end ThorTyped
