import CargoSelection

/- Source-directed straight-line rules for a Rust 2021 block segment.
   A witness supplies syntax, never values, branch decisions or output.
   The surrounding frontend must identify the live block and standard
   library bindings. The suffix stays available to the continuation. -/
namespace Independent.RustSegment
open Cargo (Bytes ascii space)
open Cargo.Inputs (Env Facts)
set_option autoImplicit false

def identChar (n : Nat) : Bool :=
  n < 128 && (n == 95 || (Char.ofNat n).isAlphanum)

def localName (s : String) : Bool :=
  let reserved := (("_ as break const continue crate else enum extern false fn for if impl in let " ++
    "loop match mod move mut pub ref return self Self static struct super trait true type unsafe use " ++
    "where while async await dyn abstract become box do final macro override priv typeof unsized " ++
    "virtual yield try Ok").toList.splitOn ' ').map String.ofList
  match s.toList with
  | [] => false
  | c :: _ => !c.isDigit && (ascii s).all identChar && !reserved.contains s

-- Ordinary // comments and whitespace only. A doc comment is an
-- attribute, so skipping it as whitespace would be incorrect.
private def skip : Bool → Bytes → Bytes
  | _, [] => []
  | true, b :: rest => skip (b != 10) rest
  | false, 47 :: 47 :: rest =>
    if rest.head? == some 47 || rest.head? == some 33 then 47 :: 47 :: rest
    else skip true rest
  | false, b :: rest => if space b then skip false rest else b :: rest

def trivia := skip false

def piece (bs : Bytes) (token : String) : Option Bytes := do
  let raw := trivia bs
  let t := ascii token
  guard (raw.take t.length == t)
  let rest := raw.drop t.length
  guard (!(t.getLast?.any identChar && rest.head?.any identChar))
  return rest

def literalOK (s : String) := (ascii s).all fun c =>
  32 ≤ c && c < 127 && ![34,92].contains c

def quote (s : String) := "\"" ++ s ++ "\""

structure Test where
  key : String
  expected : String

def Test.ok (t : Test) := !t.key.isEmpty && !t.key.contains '=' &&
  literalOK t.key && literalOK t.expected

def Test.tokens (t : Test) := ["env","::","var","(",quote t.key,")",".","as_deref",
  "(",")","==","Ok","(",quote t.expected,")"]

def Test.holds (t : Test) (env : Env) := env.lookup t.key == some t.expected

inductive Text where
  | lit (v : String)
  | name (n : String)
  | choose (test : Test) (yes no : Text)

def Text.tokens : Text → List String
  | .lit s => [quote s]
  | .name n => [n]
  | .choose t a b =>
    ["if"] ++ t.tokens ++ ["{"] ++ a.tokens ++ ["}","else","{"] ++ b.tokens ++ ["}"]

def Text.ok (names : List String) : Text → Bool
  | .lit s => literalOK s
  | .name n => localName n && names.contains n
  | .choose t a b => t.ok && a.ok names && b.ok names

def Text.eval (env locals : Env) : Text → Option String
  | .lit s => some s
  | .name n => locals.lookup n
  | .choose t a b => if t.holds env then a.eval env locals else b.eval env locals

inductive Part where
  | raw (s : String)
  | capture (n : String)

def Part.source : Part → String
  | .raw s => s
  | .capture n => "{" ++ n ++ "}"

def Part.ok (names : List String) : Part → Bool
  | .raw s => literalOK s && !s.contains '{' && !s.contains '}'
  | .capture n => localName n && names.contains n

def Part.eval (locals : Env) : Part → Option String
  | .raw s => some s
  | .capture n => locals.lookup n

inductive Code where
  | bind (n : String) (value : Text)
  | line (parts : List Part)
  | branch (test : Test) (body : Code)
  | seq (first next : Code)

def Code.tokens : Code → List String
  | .bind n v => ["let",n,"="] ++ v.tokens ++ [";"]
  | .line parts => ["println","!","(",quote (String.join (parts.map Part.source)),")",";"]
  | .branch t b => ["if"] ++ t.tokens ++ ["{"] ++ b.tokens ++ ["}"]
  | .seq a b => a.tokens ++ b.tokens

-- Check the unselected arm too. A branch-local name never escapes its block.
def Code.scope (names : List String) : Code → Option (List String)
  | .bind n v => if localName n && v.ok names then some (n :: names) else none
  | .line parts => if parts.all (Part.ok names) then some names else none
  | .branch t b => if t.ok && (b.scope names).isSome then some names else none
  | .seq a b => (a.scope names).bind fun later => b.scope later

structure State where
  locals : Env := []
  output : Bytes := []
  deriving BEq, Repr

-- Successful stdout writes on this restricted ASCII grammar. IO failure
-- is a separate machine case and cannot be proved away with this rule.
def Code.eval (env : Env) (s : State) : Code → Option State
  | .bind n v => do
    let value ← v.eval env s.locals
    return {s with locals := (n,value) :: s.locals}
  | .line parts => do
    let vs ← parts.mapM (Part.eval s.locals)
    return {s with output := s.output ++ ascii (String.join vs) ++ [10]}
  | .branch t b => do
    if !t.holds env then return s
    let after ← b.eval env s
    return {s with output := after.output}
  | .seq a b => (a.eval env s).bind fun after => b.eval env after

structure Residual where
  state : State
  rest : Bytes
  deriving BEq, Repr

-- After a braced statement, require an unambiguous next statement or
-- closing brace. Otherwise an 'else' or postfix expression could be lost.
def boundary (rest : Bytes) : Bool :=
  (trivia rest).isEmpty || ["}","let","if","println"].any (fun t => (piece rest t).isSome)

def consume (program : Code) (bs : Bytes) : Option Bytes := do
  let rest ← program.tokens.foldlM piece bs
  guard (program.tokens.getLast? != some "}" || boundary rest)
  return rest

def run (program : Code) (env : Env) (initial : State) (bs : Bytes) :
    Option Residual := do
  guard (initial.locals.all fun pair => localName pair.1 && (ascii pair.2).all (· < 128))
  let rest ← consume program bs
  let _ ← program.scope (initial.locals.map Prod.fst)
  let s ← program.eval env initial
  return ⟨s,rest⟩

def environment (t : Facts) (other : Env) : Env :=
  [("CARGO_CFG_TARGET_OS",t.os),("CARGO_CFG_TARGET_ENV",t.abi)] ++ other

theorem checked (code : Code) (env : Env) (s : State) (bs : Bytes) (next : Residual)
    (done : run code env s bs = some next) :
    consume code bs = some next.rest ∧ (code.scope (s.locals.map Prod.fst)).isSome ∧
    code.eval env s = some next.state := by
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at done
  obtain ⟨_,_,_,read,names,scope,_,eval,rfl⟩ := done
  exact ⟨read,Option.isSome_iff_exists.mpr ⟨names,scope⟩,eval⟩

theorem composition (first next : Code) (env : Env) (s : State) :
    (Code.seq first next).eval env s =
      (first.eval env s).bind fun after => next.eval env after := by
  rw [Code.eval]

theorem branchScope (test : Test) (body : Code) (env : Env) (s after : State)
    (h : (Code.branch test body).eval env s = some after) :
    after.locals = s.locals := by
  rw [Code.eval] at h
  split at h
  · cases h; rfl
  · cases result : body.eval env s <;> rw [result] at h
    · contradiction
    · cases h; rfl

end Independent.RustSegment
