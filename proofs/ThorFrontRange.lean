import ThorFrontResolve
import ThorFrontBytes

/- Independent byte-to-packet derivation for integer aliases, nested typed
   ranges, identifier and decimal bounds, and discarded reads. Register
   values on entry to the body only. No native node, scope, or symbol id
   enters the source reader. The fragment checks translation observations,
   not integer overflow or general well-typedness. -/
namespace ThorFrontRange
open ThorInput ThorIndexRoute ThorIndexFrontend

abbrev Link := Nat × Nat
abbrev Item := Row × Option Link
abbrev Env := List (Bytes × Link)

def finish (t : Token) := t.pos + t.text.length
def extent (t : Token) : Span := (t.pos,finish t)
def text (t : Token) := String.ofList (t.text.map Char.ofNat)
def isTok (t : Token) (s : String) := t.text == word s

def row (kind : String) (s : Span) (parent : Nat)
    (roles : List (String × Span) := []) (groups : List (String × List Span) := [])
    (op := "") : Item :=
  (⟨kind,s,some parent,"",op,0,⟨roles,groups⟩⟩,none)

def identRow (t : Token) (p : Nat) (target : Option Link) : Item :=
  (⟨"Ident",extent t,some p,text t,"",0,⟨[],[]⟩⟩,target)

def decl (t : Token) (rhs : Span) : Item :=
  row "Declaration" (t.pos,rhs.2) 0 [] [("attributes",[]),("names",[extent t]),("values",[rhs])]

def bound (env : Env) (p : Nat) (t : Token) : Option Item := do
  if identifier t.text then
    let link ← env.lookup t.text
    return identRow t p (some link)
  guard (!t.text.isEmpty && t.text.all digit)
  return row "Literal" (extent t) p [] [] "integer"

theorem namedBound {env p t} (id : identifier t.text = true) :
    bound env p t = (env.lookup t.text).map (fun link => identRow t p (some link)) := by
  simp [bound,id]
  cases env.lookup t.text <;> rfl

def enter (env : Env) (binder : Token) (i : Nat) : Env :=
  (binder.text,(i,i+2)) :: env

theorem shadows (env binder i) :
    (enter env binder i).lookup binder.text = some (i,i+2) := by simp [enter]

theorem other (env binder i name) (diff : name ≠ binder.text) :
    (enter env binder i).lookup name = env.lookup name := by
  simp [enter,List.lookup,beq_eq_false_iff_ne.mpr diff]

def boundary (ts : Tokens) : Option Tokens :=
  match ts with
  | t::rest => if isTok t ";" then some rest else if isTok t "}" then some ts else none
  | _ => none

def statements (types : Env) : Nat → Env → Nat → Nat → Tokens →
    Option (List Item × Token × Tokens)
  | 0,_,_,_,_ => none
  | fuel+1,env,p,i,ts => do
    let first::rest := ts | none
    if isTok first "}" then return ([],first,rest)
    if isTok first "_" then
      let eq::x::tail := rest | none
      guard (isTok eq "=")
      let link ← env.lookup x.text
      let next ← boundary tail
      let (more,last,after) ← statements types fuel env p (i+3) next
      let assign := row "Assignment" (first.pos,finish x) p []
        [("lhs",[extent first]),("rhs",[extent x])] "="
      return (assign :: identRow first i none :: identRow x i (some link) :: more,last,after)
    let b::colon::ty::kw::lo::d::e::op::hi::brace::tail := rest | none
    guard (isTok first "for" && identifier b.text && isTok colon ":" && isTok kw "in" &&
      isTok d "." && isTok e "." && (isTok op "=" || isTok op "<") &&
      finish d == e.pos && finish e == op.pos && isTok brace "{")
    let typeId ← types.lookup ty.text
    guard ((env.lookup ty.text).isNone)
    let left ← bound env (i+4) lo
    let right ← bound env (i+4) hi
    let (inside,last,suffix) ← statements types fuel (enter env b i) (i+7) (i+8) tail
    let next ← boundary suffix
    let (more,close,after) ← statements types fuel env p (i+8+inside.length) next
    let block := (brace.pos,finish last)
    let expr := (lo.pos,finish hi)
    let binding := (b.pos,finish ty)
    let hdr := row "Range" (first.pos,finish last) p
      [("body",block),("expr",expr),("value_type",extent ty)]
      [("bindings",[binding]),("names",[extent b])]
    let pair := row "FieldValue" binding i [("field",extent b),("value",extent ty)]
    let range := row "Binary" expr i [("left",extent lo),("right",extent hi)] [] (".." ++ text op)
    return ([hdr,pair,identRow b (i+1) (some (i,i+2)),identRow ty (i+1) (some typeId),
      range,left,right,row "Block" block i] ++ inside ++ more,close,after)

def separator (a b : Token) :=
  isTok a ":" && isTok b ":" && finish a == b.pos

def declarations : Nat → Env → Nat → Tokens → Option (List Item)
  | 0,_,_,_ => none
  | fuel+1,types,i,ts => do
    let n::a::b::value::tail := ts | none
    guard (separator a b)
    if isTok n "main" then
      let l::r::brace::body := tail | none
      guard (isTok value "proc" && isTok l "(" && isTok r ")" && isTok brace "{")
      let (items,last,[semi]) ← statements types body.length [] (i+5) (i+6) body | none
      guard (isTok semi ";")
      let block := (brace.pos,finish last)
      let procSpan := (value.pos,finish last)
      let sig := (value.pos,finish r)
      let fields := (r.pos,r.pos)
      return [decl n procSpan, identRow n i (some (i,i+1)),
        row "Procedure" procSpan i [("body",block),("type",sig)] [("where",[])],
        row "ProcedureType" sig (i+2) [("params",fields)],row "Fields" fields (i+3),
        row "Block" block (i+2)] ++ items
    guard (identifier n.text && (types.lookup n.text).isNone && isTok value "int")
    let semi::rest := tail | none
    guard (isTok semi ";")
    let more ← declarations fuel ((n.text,(i,i+1))::types) (i+3) rest
    return decl n (extent value) :: identRow n i (some (i,i+1)) :: identRow value i none :: more

-- The scanner omits comments. The Odin visitor also emits a row for the
-- last documentation group attached to the package. Preserve its index:
-- dropping that row would shift every following declaration and use.
inductive PrefixMode where
  | gap (newline : Bool)
  | line (start : Nat)
  | block (start depth : Nat)

def docs : Bytes → Nat → PrefixMode → Option Span → Option Span
  | [],_,.gap _,prev => prev
  | [],_,_,_ => none
  | 47::47::cs,n,.gap _,prev => docs cs (n+2) (.line ((prev.map Prod.fst).getD n)) none
  | 47::42::cs,n,.gap _,prev => docs cs (n+2) (.block ((prev.map Prod.fst).getD n) 0) none
  | 10::cs,n,.gap seen,prev => docs cs (n+1) (.gap true) (if seen then none else prev)
  | _::cs,n,.gap seen,prev => docs cs (n+1) (.gap seen) prev
  | 13::10::cs,n,.line start,_ => docs cs (n+2) (.gap true) (some (start,n))
  | 10::cs,n,.line start,_ => docs cs (n+1) (.gap true) (some (start,n))
  | _::cs,n,.line start,_ => docs cs (n+1) (.line start) none
  | 47::42::cs,n,.block start d,_ => docs cs (n+2) (.block start (d+1)) none
  | 42::47::cs,n,.block start d,_ =>
    if d == 0 then docs cs (n+2) (.gap false) (some (start,n+2))
    else docs cs (n+2) (.block start (d-1)) none
  | _::cs,n,.block start d,_ => docs cs (n+1) (.block start d) none


def read (src : Bytes) : Option (List Item) := do
  let pkg::name::semi::ts ← scan src 0 [] [] | none
  guard (isTok pkg "package" && isTok name "main" && isTok semi ";")
  let lead := (docs (src.take pkg.pos) 0 (.gap false) none).toList.map fun s => row "Other" s 0
  let ds ← declarations ts.length [] (1+lead.length) ts
  let file : Row := ⟨"File",(0,src.length),none,"main","",0,⟨[("package",extent name)],[]⟩⟩
  return (file,none)::(lead ++ ds)

def packet (items : List Item) : ThorFrontResolve.Input :=
  ⟨items.map Prod.fst,[],[],[],[]⟩

def targets (out : List ThorFrontResolve.Observation) := out.map fun x => x.2.2.1

def agrees (src : Bytes) (raw : Wire) (out : List ThorFrontResolve.Observation) :=
  (read src).any fun items =>
    decide (items.map Prod.fst = raw) && decide (items.map Prod.snd = targets out) &&
      ThorFrontResolve.accepts src (packet items) out

theorem certified {src raw out} (h : agrees src raw out = true) :
    ∃ items, read src = some items ∧ items.map Prod.fst = raw ∧
      items.map Prod.snd = targets out ∧ ThorFrontResolve.observe (packet items) = out := by
  unfold agrees at h
  cases result : read src with
  | none => simp [result] at h
  | some items =>
    simp only [result,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨items,rfl,h.1.1,h.1.2,(ThorFrontResolve.exact.mp h.2).2⟩

theorem unique {src raw out raw' out'} (h : agrees src raw out = true)
    (h' : agrees src raw' out' = true) : raw = raw' ∧ out = out' := by
  obtain ⟨items,r,eq,_,table⟩ := certified h
  obtain ⟨other,s,eq',_,table'⟩ := certified h'
  rw [r] at s
  cases s
  exact ⟨eq.symm.trans eq',table.symm.trans table'⟩

end ThorFrontRange
