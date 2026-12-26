import P3GeneralSourceHashContent

namespace Production.Standard.General.Source.Raw.Hashing
open PartC (Effect Site)
open Sequence.Fold Control Resolved.Core Equations
open ThorFrontParse (Tree)
set_option autoImplicit false

inductive Algorithm where
  | xxh3 | xxh64 | fnv
  deriving DecidableEq

def algorithm (u : Frontend.Unit) : Option Tree → Option Algorithm
  | none => some .xxh3
  | some t => do
    match ← spelling u (Opt.ungroup t) with
    | ".XXH3_64" => return .xxh3
    | ".XXH64" => return .xxh64
    | ".FNV64a" => return .fnv
    | _ => none

structure Request (c : Body.Context) where
  site : Site
  recover : Bool
  algo : Algorithm
  ty : Ground
  written : List (String × Body.Piece c)
  project : Control.Project Item

def labels (t : Tree) : Option (List String) := do
  let args ← group t "args"
  let seeded := args.any fun x => (header x).kind == "FieldValue" &&
    (child x "field").any fun y => (header y).name == "seed"
  match args.length with
  | 1 => return ["value"]
  | 2 => return ["value",if seeded then "seed" else "algorithm"]
  | 3 => return ["value","algorithm","seed"]
  | _ => none

def request (c : Body.Context) (env : Lexical) (t : Tree) : Option (Request c) := do
  let name ← Service.memberName c env t .hash <|> Service.memberName c env t .basic
  guard (name == "hash" || name == "try_hash")
  let keys ← labels t
  let a ← Service.associate c.unit t keys
  let sorted ← Service.arrange a.positions a.args
  let mode ← algorithm c.unit ((keys.zip sorted).lookup "algorithm")
  let term ← Body.expression c env (← sorted.head?)
  let [ty] ← term.inferred | none
  let mut written := []
  for (arg,pos) in a.args.zip a.positions do
    let p := site c.unit arg
    let key ← keys[pos]?
    -- The accepted algorithm choices are enum constants. A runtime
    -- selector with effects cannot use this rule.
    match key with
    | "value" => written := (key,← Body.place c p term [(ty,.value)])::written
    | "seed" =>
      let e ← Body.expression c env arg
      written := (key,← Body.place c p e [(.native "u64",.value)])::written
    | "algorithm" => pure ()
    | _ => return ← none
  let xs := written.reverse.map Prod.snd
  guard (xs.all fun x => x.tests.all (·.value))
  let rows ← Initial.graph c.src c.answers c.cmd (xs.flatMap (·.targets))
  guard (Views.valid rows)
  return ⟨site c.unit t,name == "try_hash",mode,ty,written.reverse,Body.executableBody rows c.head.key⟩

variable {c : Body.Context}

def arguments (r : Request c) (env : Layout.Activation Item) :=
  Control.ordered (r.written.map fun x => Layout.instantiate x.2.code env)

-- No digest may be chosen by a witness. The two native operations
-- remain requests for the selected library with the specified inputs.
inductive Outcome where
  | done (number : ValueHash.Word) (error : Option Error)
  | panic (site : Site) (error : Error)
  | native (algo : Algorithm) (bytes : ThorInput.Bytes) (seed : ValueHash.Word)
  deriving DecidableEq

def finish (p : Site) (recover : Bool) (algo : Algorithm) (seed : ValueHash.Word) :
    Except Error ThorInput.Bytes → Outcome
  | .error e => if recover then .done 0 (some e) else .panic p e
  | .ok bytes => if algo == .fnv then .done (ValueHash.digest bytes seed) none
    else .native algo bytes seed

def deliver (r : Request c) (addr : Addresses) (h : Heap) (args : List Item) : Option Outcome := do
  guard (args.length == r.written.length)
  let actual := (r.written.map Prod.fst).zip args
  let x ← actual.lookup "value"
  let mut seed := 0
  if let some item := actual.lookup "seed" then
    let (.word ⟨false,64⟩,integer) ← Scalars.integralValue item | none
    seed := integer.toNat
  let bs ← (content (Objects.language c.src c.answers) addr h r.ty x).run
  return finish r.site r.recover r.algo (BitVec.ofNat 64 seed) bs

structure Interprets (env : Lexical) (tree : Tree) (locals : Layout.Activation Item)
    (r : Request c) (addr : Addresses) (h k : Heap) (serial last : Nat)
    (es : List Effect) (out : Outcome) : Prop where
  source : request c env tree = some r
  evaluated : ∃ xs, Control.Runs r.project (arguments r locals) h serial es (.normal xs) k last ∧
    deliver r addr k xs = some out

theorem result (p recover seed left right) :
    finish p recover .fnv seed (.ok (left ++ right)) =
      .done (right.foldl ValueHash.step (ValueHash.digest left seed)) none := by
  simp [finish,ValueHash.chunks]

theorem failure (p algo seed e) :
    finish p true algo seed (.error e) = .done 0 (some e) ∧
    finish p false algo seed (.error e) = .panic p e := ⟨rfl,rfl⟩

end Production.Standard.General.Source.Raw.Hashing
