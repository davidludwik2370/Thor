import P3Receipt

/- This encoding is internal to the proof. No concatenation of names
   and paths and no reinterpretation of a collection path as a switch.
   The source judgment records its effective configuration independently
   of the compiler and its output manifest. -/
namespace Production
set_option autoImplicit false

structure Options where
  cwd : String
  tool : String
  command : String
  flags : List String
  collections : List (String × String)
  deriving DecidableEq

namespace Options

def encode (opts : Options) :=
  opts.cwd :: opts.tool :: opts.command :: opts.flags.length.repr :: opts.flags ++ opts.collections.flatMap fun p => [p.1,p.2]

def pairs : List String → Option (List (String × String))
  | [] => some []
  | [_] => none
  | key::value::rest => (pairs rest).map ((key,value) :: ·)

def decode (args : List String) : Option Options := do
  let cwd::tool::command::size::tail := args | none
  let n ← size.toNat?
  let paths ← pairs (tail.drop n)
  let opts : Options := ⟨cwd,tool,command,tail.take n,paths⟩
  guard (opts.encode == args)
  return opts

theorem recoverPairs (items : List (String × String)) :
    pairs (items.flatMap fun p => [p.1,p.2]) = some items := by
  induction items with
  | nil => rfl
  | cons head tail ih => simp [pairs,ih]

theorem decodeExact (opts : Options) : decode opts.encode = some opts := by
  simp [decode,encode,Nat.toNat?_repr,recoverPairs,guard]

theorem canonical {args opts} : decode args = some opts ↔ args = encode opts := by
  constructor
  · intro ok
    unfold decode at ok
    split at ok
    · rename_i cwd tool command size rest shape
      simp only [bind,Option.bind_eq_some_iff,guard,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,_,_,_,_,test,eq⟩ := ok
      cases eq
      split at test
      · exact (eq_of_beq (by assumption)).symm
      · contradiction
    · contradiction
  · rintro rfl; exact decodeExact _

theorem unique {x y : Options} (same : encode x = encode y) : x = y :=
  Option.some.inj ((decodeExact x).symm.trans (by rw [same,decodeExact]))

theorem sameSettings {l r : Native.Entry} {x y : Options}
    (same : l.prefix ++ encode x = r.prefix ++ encode y) :
    l.prefix = r.prefix ∧ x = y := by
  obtain ⟨front,tail⟩ := List.append_inj same (by cases l <;> cases r <;> rfl)
  exact ⟨front,unique tail⟩

example : decode ["src","odin","build","2","-flag","a=b","lib","dir with spaces"] =
    some ⟨"src","odin","build",["-flag","a=b"],[("lib","dir with spaces")]⟩ := canonical.mpr rfl

theorem noOrphan (key : String) (opts : Options) : decode ["src","odin","build","0",key] ≠ some opts := by
  intro parsed
  have h := canonical.mp parsed
  obtain ⟨cwd,tool,cmd,flags,paths⟩ := opts
  cases flags with
  | nil => cases paths <;> simp [encode] at h
  | cons head tail =>
    have length := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).2).1
    have : (0 : Nat).repr = (head :: tail).length.repr := length
    have := Nat.repr_injective this
    simp at this

example : encode ⟨"src","odin","build",["-flag","value"],[]⟩ ≠
    encode ⟨"src","odin","build",[],[("-flag","value")]⟩ := by
  decide +kernel

end Options
end Production

namespace Production.Origins
open PartC
open ThorInput (Bytes)
set_option autoImplicit false

-- Directory keys and exact output paths use the same separator convention.
-- An empty directory denotes a literal key, including a full physical path.
def key (dir leaf : String) :=
  if dir.isEmpty || dir.endsWith "/" then dir ++ leaf else dir ++ "/" ++ leaf

@[simp] theorem literal (name) : key "" name = name := by simp [key]
example : key "/" "m.thor" = "/m.thor" := by decide +kernel
example : key "src/" "m.thor" = key "src" "m.thor" := by decide +kernel
example : key "" "m.thor" ≠ key "/" "m.thor" := by decide +kernel

structure Request where
  cwd : String
  argv : List String
  stdin : Bytes
  overlay : List (String × String)

def request (x : Input) : Request := ⟨x.cwd,x.argv,x.stdin,x.overlays.map (·.key)⟩

end Production.Origins
