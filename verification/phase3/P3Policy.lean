import P3Stage
import P3Access

/- Phase selection precedes execution. Ineligible optional work retains
   its call. Once scheduled, a failure cannot fall back to runtime. -/
namespace Production.Standard.Stage
open PartC Calls
set_option autoImplicit false

inductive Mode where
  | required | normal | aggressive | overrideAll
  deriving DecidableEq

def mode (c : Argv.Command) : Mode :=
  match c.comptime with
  | "required" => .required
  | "aggressive" => .aggressive
  | "override" => .overrideAll
  | _ => if c.flags.contains "-debug" then .required else .normal

def enabled (m : Mode) (pureFn : Bool) : Bool :=
  match m with
  | .required => false
  | .normal => pureFn
  | .aggressive | .overrideAll => true

-- Required results and previously selected optional results are known.
-- A retained call or read of runtime storage is not a constant.
mutual
  def knownStep : Step → Bool
    | .push _ | .required .. | .negate | .binary _ | .arithmetic .. | .reduce .. | .duplicate | .interval _ | .construct .. | .project _ => true
    | .short _ body => known body
    | _ => false
  def known : List Step → Bool
    | [] => true
    | x::xs => knownStep x && known xs
end

def eligible (fs : Calls.Package) (body : List Step) : Bool :=
  let table := fs.map fun (key,f) => (key,inspectCode false f.code)
  let e := expand table.length table (inspectCode true body)
  e.stopped.isNone && !e.hasStorage

def automatic (fs : Calls.Package) (m : Mode) (p : Site) (t : Ty)
    (fn : Bool) (xs : List Step) : List Step :=
  if enabled m fn && known xs.dropLast && eligible fs xs then [.required p t false xs] else xs

-- The argument to an explicit #run is evaluated by its own helper.
-- Do not schedule its root twice. A nested explicit request survives.
mutual
  def mark (fs : Calls.Package) (m : Mode) (allow : Bool) : Step → List Step
    | .required p t retain body => [.required p t retain (markAll fs m false body)]
    | .retained p body =>
      if m == .overrideAll then markAll fs m allow body
      else .barrier p :: markAll fs m false body
    | .candidate p t fn controls body =>
      let xs := markAll fs m allow body
      if !allow then xs
      else if controls && m == .required && fn && known xs.dropLast && eligible fs xs then
        [.required p t true xs]
      else automatic fs m p t fn xs
    | .short skip body => [.short skip (markAll fs m allow body)]
    | .branch p a b => [.branch p (markAll fs m allow a) (markAll fs m allow b)]
    | .loop p a b => [.loop p (markAll fs m allow a) (markAll fs m allow b)]
    | .again p a b => [.again p (markAll fs m allow a) (markAll fs m allow b)]
    | x => [x]
  def markAll (fs : Calls.Package) (m : Mode) (allow : Bool) : List Step → List Step
    | [] => []
    | x::xs => mark fs m allow x ++ markAll fs m allow xs
end

def annotate (m : Mode) (src : Calls.Package) : Calls.Package :=
  -- Summarize actual bodies under this mode's barrier policy first.
  -- Thus forward edges and mutually recursive declarations see exactly
  -- the same assumptions, regardless of declaration order.
  let summary := src.map fun (key,f) => (key,{f with code := markAll [] m false f.code})
  src.map fun (key,f) => (key,{f with code := markAll summary m true f.code})

theorem explicit (fs m allow p t retain body) :
    mark fs m allow (.required p t retain body) = [.required p t retain (markAll fs m false body)] :=
  by rw [mark]

theorem retained {m} (keep : m ≠ Mode.overrideAll) (fs allow p body) :
    mark fs m allow (.retained p body) = .barrier p :: markAll fs m false body := by
  simp [mark,keep]

theorem optional {fs m p t fn xs} (pick : automatic fs m p t fn xs ≠ xs) :
    enabled m fn ∧ known xs.dropLast ∧ eligible fs xs ∧
      automatic fs m p t fn xs = [.required p t false xs] := by
  unfold automatic at *
  split at pick <;> simp_all

theorem sameNames (fs m) : (annotate m fs).map Prod.fst = fs.map Prod.fst := by
  simp [annotate,List.map_map,Function.comp_def]

end Production.Standard.Stage

namespace Production.Standard.Calls
set_option autoImplicit false

def recognize (p : PartC.Platform) (i : Origins.Prepared) : Option Package := do
  let fs := Stage.annotate .normal (← Access.checked (← readBodies p i))
  guard (Stage.admitted fs)
  return fs

end Production.Standard.Calls
