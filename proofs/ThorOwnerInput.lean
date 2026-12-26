import ThorOwnerParse
import ThorUnwind

/- Exact replay of captured allocators, pure result slots and temporary
   expression scopes. The target can propose diagnostic labels and a
   bijective choice of fresh suffixes, never a source or destination. -/
namespace ThorOwnerInput
open ThorInput (Bytes Edit word decimal applyEdits)
open ThorOwnerParse
open ThorLifetime

structure Hints where
  salt : Bytes
  scopes : List Nat
  sites : List (Nat × Nat)

def span (src : Bytes) (a b : Nat) := (src.drop a).take (b-a)

def wrap (src p : Bytes) (f : Wrapper) (site t u : Nat) : List Edit :=
  let key := p ++ word "pure_" ++ decimal f.fnStart ++ [95]
  let alloc := key ++ word "allocator"
  let slot := key ++ word "slot_0"
  let val := slot ++ word "_value"
  let ret := key ++ word "result_0"
  let proc := key ++ word "body"
  let check := [10] ++ p ++ word "pure_validate_4f53cda18c2baa0c("
  let marker := fun i => word ",true,false,0,\" [" ++ p ++ word "pure_type_site_" ++
    decimal site ++ [95] ++ decimal i ++ word "]\")\n"
  let init := [10] ++ alloc ++ word ":=context.allocator\n" ++
    check ++ word "type_of(" ++ f.param.text ++ word "),false" ++ marker t ++
    check ++ word "[]int,true" ++ marker u ++ ThorStructured.scratch p f.fnStart
  let inner := [10] ++ proc ++ word "::proc(" ++ slot ++ word ":^$" ++ slot ++ word "_T," ++
    key ++ word "procedure:string," ++ alloc ++ word ":$" ++ alloc ++ word "_T," ++
    span src f.param.pos f.paramEnd ++ word ")->(" ++ ret ++ word ":[]int){\ndefer{" ++
    slot ++ word "^=" ++ p ++ word "pure.promote(" ++ ret ++ [44] ++ alloc ++ word ")}\n"
  let leave := [123] ++ ret ++ [61] ++ span src f.expr f.endExpr ++
    word ";return transmute(type_of(" ++ ret ++ word "))" ++ ret ++ [125]
  let invoke := word "}\n" ++ val ++ word ":[]int\n" ++ proc ++ word "(&" ++ val ++
    word ",#procedure," ++ alloc ++ [44] ++ f.param.text ++ word ")\nreturn " ++ val ++ [10]
  [⟨f.fnStart,f.fnStart+2,word "proc"⟩,⟨f.afterOpen,f.afterOpen,init ++ inner⟩,
   ⟨f.ret,f.endExpr,leave⟩,⟨f.close,f.close,invoke⟩]

def capture (p : Bytes) (s : Scoped) (n : Nat) : List Edit :=
  let a := p ++ word "scope_allocator_" ++ decimal n
  let save := a ++ word "_value := context.allocator; " ++ a ++ word " := &" ++ a ++ word "_value; "
  let drop := word "; defer { " ++ p ++ word "scoped.cleanup(&" ++ s.name.text ++
    word ", " ++ a ++ word "^) }"
  let change := if s.immutable then [Edit.mk (s.operatorEnd-1) s.operatorEnd [61]] else []
  [⟨s.name.pos,s.name.pos,save⟩,⟨s.tilde,s.tilde+1,[]⟩] ++ change ++ [⟨s.last,s.last,drop⟩]

def formatting (src p : Bytes) (q : ThorOwnerParse.Format) : Option Bytes := do
  let cap := p ++ word "capture_0"
  let scope := p ++ word "fstring_scope"
  let tmp := p ++ word "temporaries."
  let fmt := p ++ word "format."
  let key := p ++ word "format_" ++ decimal q.beginArg ++ [95]
  let build := key ++ word "builder"
  let fn := key ++ decimal q.endArg ++ word "_temporary"
  let val := p ++ word "owned_value_1"
  let call := p ++ word "fstring_expression_" ++ decimal q.call ++ [95] ++ decimal q.after
  let slots := p ++ word "fstrings_" ++ decimal q.call ++ [95]
  let args := word " :: proc \"odin\"(" ++ cap ++ word ": $" ++ p ++ word "Capture_0"
  let text := fmt ++ word "buffer_write_string(&" ++ build ++ word ", \"\")\n"
  let builder := [10] ++ fn ++ args ++ word ", " ++ scope ++ word ": ^" ++ tmp ++
    word "Scope) -> string {\n" ++ build ++ word ": " ++ fmt ++ word "Buffer = ---\n" ++
    fmt ++ word "buffer_init(&" ++ build ++ word ")\ndefer " ++ fmt ++
    word "buffer_destroy(&" ++ build ++ word ")\n" ++ text ++ val ++ word " := (" ++ cap ++
    word "^)\n" ++ fmt ++ word "write_spec(&" ++ build ++ word ".builder," ++ val ++
    word ",grouping=false, width=0, align=.Right, fill=' ', verb='v', precision=-1, plus=false, space=false, zero=false, alternate=false)\n" ++
    text ++ word "return " ++ fmt ++ word "buffer_owned_text(&" ++ build ++ word ")\n}\n"
  let owner := [10] ++ call ++ args ++ word ") {\n" ++ slots ++ word "entries:[1]" ++
    tmp ++ word "Entry\n" ++ slots ++ word "scope: " ++ tmp ++ word "Scope = {entries=" ++
    slots ++ word "entries[:]}\n" ++ scope ++ word " := &" ++ slots ++ word "scope\ndefer " ++
    tmp ++ word "destroy(" ++ scope ++ word ")\nfmt.println(" ++ tmp ++ word "capture(" ++
    scope ++ [44] ++ fn ++ [40] ++ cap ++ word ", " ++ scope ++ word ")))\n}\n"
  let edits := [Edit.mk q.insertAt q.insertAt (builder ++ owner),
    Edit.mk q.call q.after (call ++ word "(&(" ++ q.name ++ word "))")]
  return (← applyEdits src 0 edits) ++ ThorStructured.trailer p { intrinsics := true } false ++
    word "\nimport " ++ p ++ word "format \"__thor_runtime:format\"\n\nimport " ++ p ++
    word "temporaries \"__thor_runtime:temporaries\"\n"

def render (src : Bytes) (info : Hints) (plan : Plan) : Option Bytes := do
  guard (ThorCallInput.hex 12 info.salt)
  let p := word "__thor_" ++ info.salt ++ [95]
  match plan with
  | .fmt q => formatting src p q
  | .owners fns main =>
    guard (main.owners.length == info.scopes.length && info.scopes.eraseDups == info.scopes)
    let mut sites := info.sites
    let mut changes := []
    for f in fns do
      let (site,t)::(other,u)::tail := sites | none
      guard (site == other && t != u)
      changes := changes ++ wrap src p f site t u
      sites := tail
    guard sites.isEmpty
    let captures := (main.owners.reverse.zip info.scopes).flatMap fun (s,id) => capture p s id
    let code ← applyEdits src 0 (changes ++ captures)
    let imports := if main.owners.isEmpty then []
      else word "\nimport " ++ p ++ word "scoped \"__thor_runtime:scoped\"\n"
    return code ++ ThorStructured.trailer p {} (!fns.isEmpty) ++ imports

def derive (src : Bytes) : Option (Plan × Local) := do
  let plan ← read src
  return (plan,← clean (commands plan))

def accepts (src dst : Bytes) (info : Hints) : Bool :=
  match derive src with
  | none => false
  | some (plan,_) => decide (render src info plan = some dst)

def Bound (src dst : Bytes) (info : Hints) :=
  ∃ plan s, read src = some plan ∧ render src info plan = some dst ∧
    ThorUnwind.leave (commands plan) = some (s,blank) ∧
    ∀ r, finish true (ThorLive.observe r) (ThorLive.translate r) (commands plan) = some (s,blank)

theorem checked {src dst info} (ok : accepts src dst info = true) : Bound src dst info := by
  unfold accepts at ok
  split at ok
  · contradiction
  · rename_i plan s h
    simp [derive,Option.bind_eq_some_iff] at h
    refine ⟨plan,s,h.1,of_decide_eq_true ok,?_⟩
    rw [ThorUnwind.deferred]
    exact no_remainder h.2

def packageCheck (c : ThorPackage.Config) (fs : List ThorPackage.File)
    (out : List ThorPackage.Output) (hints : List ThorPackage.Hint)
    (obs : List (Bytes × Bytes)) (info : Bytes → Hints) : Bool :=
  match fs,out,hints,obs with
  | [f],[o],[h],[] =>
    f.dir.isEmpty && !f.native && f.selected && ThorPackage.classify c f == some (true,0) &&
      f.dst == o.path && accepts f.raw o.raw (info h)
  | _,_,_,_ => false

theorem package_checked {c f o h hints}
    (ok : packageCheck c [f] [o] [h] [] hints = true) :
    f.dir = [] ∧ f.native = false ∧ f.selected = true ∧
    ThorPackage.classify c f = some (true,0) ∧ f.dst = o.path ∧ Bound f.raw o.raw (hints h) := by
  simp [packageCheck] at ok
  exact ⟨ok.1.1.1.1.1,ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,ok.1.2,
    checked (src := f.raw) (dst := o.raw) (info := hints h) (by simpa using ok.2)⟩

end ThorOwnerInput
