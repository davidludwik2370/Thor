import P3GeneralSourceBodies

/- Installed interfaces are explicit premises for reasoning about
   clients. They cannot hide a unit with retained declarations or
   authorize a package from a custom collection. Keep the partial
   export lists out of wildcard lookup. -/
namespace Production.Standard.General.Source.Raw.Service
open Reference.Surface Sequence.Fold
open ThorShipReads (World)
open ThorFrontParse (Tree)
set_option autoImplicit false

inductive Library where
  | shared | workers | graph | hash | parallel | basic
  deriving DecidableEq

def Library.key : Library → String
  | .shared => "shared"
  | .workers => "workers"
  | .graph => "graph"
  | .hash => "hash"
  | .parallel => "parallel"
  | .basic => "basic"

def Library.path (l : Library) := "thor:" ++ l.key

def Library.exports (l : Library) : Opened.Module :=
  match l with
  | .shared => Opened.projection l.path "shared" [
      "Kind","Handle","create","valid","retain","downgrade","upgrade",
      "try_read","try_write","get","set","release","create_copy","snapshot",
      "free_snapshot","copy_slice","replace_copy","create_child","child"]
  | .workers => Opened.projection l.path "workers" [
      "Job","spawn","join","read","write","split_write","wait","write_range","partition",
      "Shared","Weak_Ref","Read_Guard","Write_Guard","Cell","Weak","Reader","Writer",
      "cell","retain","downgrade","upgrade","valid","release","lock","read_lock",
      "get","set","unlock","start_cell","Counter","counter","load","store","add",
      "start_counter","exchange","compare_exchange","fetch_add","fetch_sub",
      "fetch_and","fetch_or","fetch_xor","Channel","Receiver","channel","message",
      "listen","send","cancel","Queue","queue","submit","receive","close"]
  | .graph => Opened.projection l.path "thor_graph" ["Error","deepclone","deepfree"]
  | .hash => Opened.projection l.path "thor_hash" ["Algorithm","Error","hash","try_hash"]
  | .parallel => Opened.projection l.path "parallel" ["pmap","pmap_checked"]
  | .basic => {Opened.projection l.path "basic" Standard.Library.Package.basic.members with
      exhaustive := true}

def installed (w : World) (c : Packages.Context) (fs : Files) (l : Library) :
    Option Header := do
  guard (Opened.authorized c l.path)
  let dir := Origins.absolute c.lib.win (← c.lib.installed) l.key
  let root := match c.lib.entry with | .package r _ | .single r _ => r
  guard (root != dir && fs.all fun p => p.1.file.dir != dir)
  let some (.resolved actual) := w (.binding dir) | none
  guard (actual == dir)
  return ⟨dir,l.exports.contents.name,l.exports.contents.identity⟩

theorem selected {w c fs l h} (ok : installed w c fs l = some h) :
    Opened.authorized c l.path ∧ w (.binding h.dir) = some (.resolved h.dir) ∧
      h.identity = l.exports.contents.identity ∧ ∀ p ∈ fs, p.1.file.dir ≠ h.dir := by
  simp only [installed,Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨_,auth,rt,_,_,free,last⟩ := ok
  simp [guard] at auth free
  split at last
  · rename_i actual reply
    by_cases eq : actual = Origins.absolute c.lib.win rt l.key
    · subst actual
      simp [guard] at last
      subst h
      exact ⟨auth,reply,rfl,by simpa using free.2⟩
    · simp [guard,eq] at last
      contradiction
  · contradiction

def client (w : World) (c : Packages.Context) (fs : Files) (libs : List Library) :
    Option Universe := do
  guard (libs.Nodup)
  let hs ← libs.mapM (installed w c fs)
  let p ← catalogWith hs w c fs
  let paths := libs.map Library.path
  let keep := p.libraries.filter fun lib => !paths.contains lib.path
  return ⟨fs,{p with libraries := libs.map Library.exports ++ keep},[],[]⟩

def memberName (c : Body.Context) (env : Lexical) (t : Tree) (l : Library) :
    Option String := do
  guard ((header t).kind == "Call")
  let key ← Operand.serviceKey c.src c.answers c.unit env.frames t
  let e ← Opened.unique l.exports.contents.active (·.site == (key,0,0))
  return e.name

-- Associate labels without changing the evaluation order. Each
-- service argument here has exactly one delivery. Slot indices are
-- only used to arrange the already-evaluated results.
structure Actuals where
  args : List Tree
  positions : List Nat

def associate (u : Frontend.Unit) (t : Tree) (names : List String) : Option Actuals := do
  let xs ← group t "args"
  guard (xs.length == names.length)
  let gs ← xs.mapM fun x => Direct.argument u x 1
  let (placement,_) ← Rest.groupAt t names none ⟨← spelling u (← child t "callee"),gs.map Prod.snd⟩
  let positions ← placement.args.mapM fun a => do
    let [i] := a.positions | none
    return i
  let args ← xs.mapM fun x =>
    if (header x).kind == "FieldValue" then child x "value" else some x
  guard (positions.length == xs.length && positions.all (· < xs.length) && decide positions.Nodup)
  return ⟨args,positions⟩

def arrange {α : Type} (positions : List Nat) (xs : List α) : Option (List α) := do
  guard (positions.length == xs.length)
  let tagged := positions.zip xs
  (List.range xs.length).mapM fun i => tagged.lookup i

end Production.Standard.General.Source.Raw.Service
