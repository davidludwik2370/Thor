import ThorRunParse

/- Render a candidate from independently evaluated values. The two proposed
   names can only rename private generated symbols. They cannot supply
   a result type, a number of elements, an initializer, or a switch choice. -/
namespace ThorRunOutput
open ThorInput (Bytes Edit word decimal applyEdits orderedText)
open ThorFresh
open ThorRunParse (Definition Plan)
open ThorOwnerInput (span)
open ThorCallInput (hex returnType)

structure Hints where
  salt : Bytes
  helper : Bytes

def pre (h : Hints) := word "__thor_" ++ h.salt ++ [95]

def guards (p : Bytes) (d : Definition) (debug : Bool) : List Edit :=
  if !d.fn then [] else
  let check := [10] ++ p ++ word "pure_validate_4f53cda18c2baa0c("
  let param := check ++ word "type_of(" ++ d.arg ++ word "),false,true,false,0,\" [" ++
    p ++ word "pure_type_site_3_8]\")\n"
  let result := check ++ word "int,true,true,false,0,\" [" ++ p ++ word "pure_type_site_3_11]\")\n"
  let scratch := if debug then ThorStructured.scratch p d.key else []
  [⟨d.key,d.key+2,word "proc"⟩,⟨d.brace,d.brace,param ++ result ++ scratch⟩]

def links (p : Bytes) (fn folded owned : Bool) :=
  if fn then ThorStructured.trailer p {} true else
  let line := fun s => word "\nimport " ++ p ++ word s ++ [10]
  line "meta \"base:intrinsics\"" ++
    (if folded then line "builtin \"base:builtin\"" else []) ++
    (if owned then line "pure \"__thor_runtime:pure\"" else [])

def cast (t : Bytes) (n : Nat) := t ++ [40] ++ decimal n ++ [41]
def elem (p t : Bytes) := p ++ word "meta.type_elem_type(" ++ t ++ [41]

def helperName (h : Hints) (s : Site) :=
  pre h ++ word "run_value_" ++ h.helper ++ [95] ++ decimal s.start ++ [95] ++ decimal s.stop

-- The statement emitter and store interpreter consume the same pairs.
def assignments (v : Value) := v.fields.zipIdx

def helper (h : Hints) (s : Site) (v : Value) :=
  let p := pre h
  let name := helperName h s
  let result := p ++ word "Result"
  let localName := fun k => p ++ word "materialized_" ++ decimal s.start ++ [95] ++ decimal k
  let alloc := fun x t n => x ++ word ":=" ++ p ++ word "pure.allocate_slice(" ++ t ++
    [44] ++ decimal n ++ word ",true)\n"
  let atIndex := fun x i => x ++ [91] ++ decimal i ++ word "]="
  let typ := elem p result
  let root := localName 1
  let writes := (assignments v).flatMap fun (n,i) =>
    if v.shape == .rows then
      let row := localName (i+2)
      alloc row typ 1 ++ atIndex row 0 ++ cast (elem p typ) n ++
        [10] ++ atIndex root i ++ row ++ [10]
    else atIndex root i ++ cast typ n ++ [10]
  [10] ++ name ++ word " :: proc \"odin\"($" ++ result ++ word ": typeid) -> " ++ result ++
    word " {\n" ++ alloc root result v.fields.length ++ writes ++ word "return " ++ root ++ word "\n}\n"

def emitCall (src : Bytes) (h : Hints) (s : Site) (v : Value) (folded : Bool) : Bytes :=
  let call := span src s.first s.stop
  if !folded then call else
  let p := pre h
  let ty := returnType p call 0
  match v.shape with
  | .scalar => cast ty (v.fields.headD 0)
  | .array => ty ++ [123] ++ List.intercalate [44] (v.fields.map (cast (elem p ty))) ++ [125]
  | .slice | .rows => helperName h s ++ [40] ++ ty ++ [41]

def selector : Selector → Bytes × List Bytes
  | .debug pattern => (word "ODIN_DEBUG",[word (toString pattern)])
  | .literal n ks => (decimal n,ks.map decimal)

structure Text where
  expr : Bytes
  declarations : List (Bytes × Bytes) := []
  sites : List Site

-- Lower the default first as Thor does. The error-token counter is local
-- to this expression. Helper declarations are sorted by generated name.
def renderTree (src : Bytes) (h : Hints) (d : Bool) (v : Value) (folded : Bool) :
    Branch → Bool → Nat → Text
  | .call s, on, _ => if on then ⟨emitCall src h s v folded,[],[s]⟩ else ⟨[48],[],[]⟩
  | .choose pos sel y n, on, index =>
    let b := chosen d sel
    let f := renderTree src h d v folded n (on && !b) index
    let t := renderTree src h d v folded y (on && b) (index+f.declarations.length)
    let entries := f.declarations ++ t.declarations
    let (val,patterns) := selector sel
    let p := pre h
    let name := p ++ word "validate_switch_" ++ decimal pos
    let arg := p ++ word "selector"
    let check := [10] ++ name ++ word " :: proc \"contextless\" ($" ++ arg ++ word ": $" ++ p ++
      word "Selector) -> bool {\nswitch " ++ arg ++ word " {\n" ++
      patterns.flatMap (fun k => word "case " ++ k ++ word ":\n") ++ word "case:\n}\nreturn true\n}\n"
    let cond := patterns.foldr (fun k rest => word "(true when (((" ++ val ++
      word ") == (" ++ k ++ word "))) else " ++ rest ++ [41]) (word "false")
    let code := word "((" ++ t.expr ++ word " when " ++ cond ++ word " else " ++ f.expr ++ word ") when (type_of(" ++
      name ++ [40] ++ val ++ word ")) == bool) else " ++ p ++ word "expression_error_" ++
      decimal pos ++ [95] ++ decimal (entries.length+index) ++ word "_end)"
    ⟨code,(name,check)::entries,f.sites ++ t.sites⟩

-- Count actual calls to the renderer, including residual witnesses.
-- No leaf on an inactive path can contribute a helper result, even
-- if its own condition locally selects that leaf.
theorem selected_once (src h d v folded e on index) :
    (renderTree src h d v folded e on index).sites =
      if on then [select d e] else [] := by
  induction e generalizing on index with
  | call s => cases on <;> rfl
  | choose pos sel y n hy hn =>
    cases on <;> cases test : chosen d sel <;>
      simp only [renderTree,select,test,hy,hn] <;> rfl

def allExplicit : Branch → Bool
  | .call s => s.explicit
  | .choose _ _ y n => allExplicit y && allExplicit n

def supported (q : Plan) :=
  match q.job.expr with
  | .call _ => true
  | e => allExplicit e && q.job.body.shape == Shape.scalar

def render (src : Bytes) (h : Hints) (q : Plan) (d : Bool) (edits : List Edit)
    (answer : Result) : Option Bytes := do
  guard (hex 12 h.salt && supported q)
  let (v,folded) ← match answer with
    | .folded v => some (v,true)
    | .residual v => some (v,false)
    | _ => none
  let own := v.shape == .slice || v.shape == .rows
  guard (if own then hex 12 h.helper else h.helper.isEmpty)
  let p := pre h
  let out := renderTree src h d v folded q.job.expr true 0
  let decls := if own then helper h (locate d q.job.expr) v
    else (orderedText out.declarations).flatMap Prod.snd
  let code ← applyEdits src 0 (edits ++ guards p q.defn d ++
    [⟨q.main,q.main,decls⟩,⟨q.start,q.stop,out.expr⟩])
  return code ++ links p q.defn.fn folded own

def Success : Result → Prop
  | .folded _ | .residual _ => True
  | _ => False

theorem success {src h q d edits answer dst} (ok : render src h q d edits answer = some dst) :
    Success answer := by
  cases answer <;> simp [Success]
  all_goals simp [render,guard] at ok <;> split at ok <;> contradiction

-- Materialization writes by index. Reconstructing multiple rows from
-- identical serialized contents does not coalesce distinct heap roots.
def write (buf : List Int) (op : Nat × Nat) := buf.set op.2 (Int.ofNat op.1)

theorem indexed (xs : List Nat) (i : Nat) (buf : List Int) :
    (xs.zipIdx i).foldl write buf = ThorPayload.fill i buf (xs.map Int.ofNat) := by
  induction xs generalizing i buf with
  | nil => rfl
  | cons x xs ih => simp only [List.zipIdx_cons,List.foldl_cons,List.map_cons,
      ThorPayload.fill,ih,write]

def stores (v : Value) :=
  (assignments v).foldl write (List.replicate v.fields.length 0)

theorem written (v : Value) :
    stores v = v.fields.map Int.ofNat ∧
      ∀ start, (ThorStorage.roots (restore v start)).Nodup := by
  refine ⟨?_,fun _ => ThorStorage.distinct ..⟩
  simpa [stores,assignments,indexed,ThorPayload.initialized] using
    ThorPayload.filled (v.fields.map Int.ofNat)

end ThorRunOutput
