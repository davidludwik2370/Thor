import ThorC15Index

/- The policy body alone does not establish that lookup calls it with
   the correct seven arguments. Read the call and the search that encloses
   it, then relate the argument values to the packet-derived frame.
   Inputs still include normalized nodes, symbol registration and liveness. -/
namespace ThorC15Lookup
open ThorFrontFrames ThorFrontLookup ThorFrontPolicy ThorFrontResolve ThorIndexFrontend
set_option maxRecDepth 220000
set_option maxHeartbeats 36000000
set_option synthInstance.maxSize 3200

def source : String := include_str "../rust/src/semantics.rs"

-- Interpret the installed subset of the block starting at the scope
-- iterator and ending at the return of the first active symbol.
def formal : String → Option Fact
  | "                        binder_header && decl == owner," => some .binderHeader
  | "                        Some(decl) == own_decl," => some .initializer
  | "                        owner == NodeId(0)," => some .fileScope
  | "                        ordered," => some .ordered
  | "                        site.start >= node.span.end," => some .after
  | "                        ordered && site.start < node.span.end && source.group(decl, \"names\").contains(&reference.node)," => some .declarationName
  | "                        own_field.is_some_and(|field| source.group(field, \"names\").contains(&symbol.name_node))," => some .fieldInput
  | _ => none

def read (s : String) : Option (List Fact) := do
  let lines := ThorC15Read.lines s
  let _::rest := lines.dropWhile (· != "pub use crate::ast::frontend_rules::opens as is_scope;") | none
  let lookup := rest.dropWhile (· != "    pub fn lookup(&self, reference: Ref, name: &str) -> Option<usize> {")
  guard (lookup.take 8 == ["    pub fn lookup(&self, reference: Ref, name: &str) -> Option<usize> {",
    "        crate::profile::count(\"lookup.calls\", 1);",
    "        let source = &self.sources[reference.file];",
    "        if let Some(symbol) = self.using_symbols.get(&reference) {",
    "            if source.text(reference.node) == name {",
    "                return Some(*symbol);",
    "            }",
    "        }"])
  let loop := lookup.drop 8
  guard (loop.take 45 == ["        for owner in self.index.scopes(reference) {",
    "            if let Some(ids) = self.scopes.get(&Ref { file: reference.file, node: owner }).and_then(|names| names.get(name)) {",
    "                let site = source.node(reference.node).span;",
    "                // Synthetic comprehension bodies can span the entire range,",
    "                // including its iterable. Use tree membership, not byte overlap.",
    "                let inside = |id| id == reference.node || source.is_descendant(reference.node, id);",
    "                let binder_header = match source.node(owner).kind {",
    "                    crate::kind::Kind::Range | crate::kind::Kind::TypeSwitch => {",
    "                        let in_body = if source.node(owner).kind == \"Range\" {",
    "                            source.role(owner, \"body\").is_some_and(inside)",
    "                        } else {",
    "                            source.ancestors(reference.node).any(|id| {",
    "                                let arm = source.node(id);",
    "                                arm.kind == \"Case\"",
    "                                    && arm.parent.and_then(|p| source.node(p).parent) == Some(owner)",
    "                                    && arm.spans.get(\"colon\").is_some_and(|colon| site.start >= colon.end)",
    "                            })",
    "                        };",
    "                        let at_name = !in_body && source.group(owner, \"names\").iter().copied().any(inside);",
    "                        crate::ast::frontend_rules::header(at_name, in_body)",
    "                    }",
    "                    _ => false,",
    "                };",
    "                let own_decl = source.ancestors(reference.node).find(|id| {",
    "                    matches!(source.node(*id).kind, crate::kind::Kind::Declaration)",
    "                        && source.node(*id).mutable",
    "                        && !source.group(*id, \"names\").contains(&reference.node)",
    "                });",
    "                let own_field = source.ancestors(reference.node).find(|id| {",
    "                    matches!(source.node(*id).kind, crate::kind::Kind::Field)",
    "                        && [\"type\", \"default\"].iter().any(|role| {",
    "                            source.role(*id, role).is_some_and(|part| {",
    "                                source",
    "                                    .node(part)",
    "                                    .span",
    "                                    .contains(source.node(reference.node).span)",
    "                            })",
    "                        })",
    "                });",
    "                if let Some(id) = ids.iter().find(|id| {",
    "                    let symbol = &self.symbols[**id];",
    "                    let decl = symbol.reference.node;",
    "                    let node = source.node(decl);",
    "                    let ordered = node.kind == \"Declaration\" && node.mutable;",
    "                    binding_policy::visible("])
  let [a,b,c,d,e,f,g,
    "                    ) && self.active_definition(symbol.reference)",
    "                }) {",
    "                    return Some(*id);",
    "                }",
    "            }",
    "        }"] := (loop.drop 45).take 13 | none
  [a,b,c,d,e,f,g].mapM formal

theorem decoded : read source = some params := by decide +kernel

-- In the runtime the owner of a lookup bucket and the declaration
-- under consideration are separate. Only binders in these two kinds
-- of frame use the frame itself as their declaration.
def Placed (w : Wire) (b : Binding) :=
  tag w b.decl = "Range" ∨ tag w b.decl = "TypeSwitch" → b.decl = b.frame

theorem direct {w a l b} (mem : b ∈ declarations w a l) : Placed w b := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp mem
  cases own : owner w a l i with
  | none => simp [own] at h
  | some frame =>
    simp only [own,List.mem_filterMap] at h
    obtain ⟨j,_,found⟩ := h
    simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at found
    obtain ⟨_,_,_,_,rfl⟩ := found
    intro tagEq
    rcases tagEq with e | e <;> simp [owner,e] at own <;> exact own

theorem placement {w a l ps b} (mem : b ∈ bindings w a l ps) : Placed w b := by
  unfold bindings at mem
  split at mem
  · exact direct mem
  rcases List.mem_append.mp mem with h|h
  · exact direct h
  obtain ⟨d,_,h⟩ := List.mem_flatMap.mp h
  split at h
  · by_cases field : tag w d.decl = "Field"
    · unfold promotedFields at h
      simp only [Id.run] at h
      repeat' first | split at h | contradiction
      all_goals
        simp only [pure,List.mem_flatMap] at h
        obtain ⟨i,_,h⟩ := h
        split at h
        · contradiction
        simp only [List.mem_filterMap,bind,Option.bind_eq_some_iff,Option.some.injEq] at h
        obtain ⟨_,_,_,_,_,_,rfl⟩ := h
        simp [Placed,field]
    · simp [promotedFields,field] at h
  · contradiction

-- A missing grandparent is None in Rust. Mapping None to zero works
-- for a type-switch owner only because zero is the file, never a switch.
open ThorC15Scope in
def grand (w : Wire) (j d : Nat) := ((parent w j).bind (parent w)) == some d

open ThorC15Scope in
theorem grandExact {w : Wire} (root : parent w 0 = none) {d : Nat} (pos : d ≠ 0) (j) :
    grand w j d = (upId w (upId w j) == d) := by
  have flip : (0 == d) = false := beq_eq_false_iff_ne.mpr (Ne.symm pos)
  change _ = (((parent w ((parent w j).getD 0)).getD 0) == d)
  unfold grand
  cases parent w j with
  | none => simp [root,flip]
  | some p =>
    simp only [Option.bind_some,Option.getD_some]
    cases parent w p <;> simp [flip]

def rustHeader (w : Wire) (l : Links) (i frame : Nat) : Bool :=
  let parents := ancestors w w.length i
  let inside := fun j => j == i || parents.contains j
  let body := if tag w frame == "Range" then (edge l frame "body").any inside else
    parents.any fun j =>
      tag w j == "Case" && grand w j frame &&
      (w[j]?.bind fun r => r.wire.roles.lookup "colon").any fun span => (interval w i).1 ≥ span.2
  let atName := !body && (ids l frame).any inside
  (tag w frame == "Range" || tag w frame == "TypeSwitch") && (!body && !atName)

def Root (w : Wire) := tag w 0 = "File" ∧ ThorC15Scope.parent w 0 = none

theorem headerEq (w l i d) (root : Root w) :
    rustHeader w l i d = binderHeader w l i d (ancestors w w.length i) := by
  have mask (b a : Bool) : (!b && !(!b && a)) = ThorFrontSyntax.header a b := by
    cases b <;> cases a <;> rfl
  by_cases zero : d = 0
  · subst d
    simp [rustHeader,binderHeader,root.1]
  simp only [rustHeader,mask,binderHeader,grandExact root.2 zero]
  repeat' split <;> simp_all

theorem passHeader {w b} (root : Root w) (ok : Placed w b) (l i) :
    (rustHeader w l i b.frame && b.decl == b.frame) =
    binderHeader w l i b.decl (ancestors w w.length i) := by
  by_cases same : b.decl = b.frame
  · simp [same,headerEq w l i _ root]
  · have no : ¬(tag w b.decl = "Range" ∨ tag w b.decl = "TypeSwitch") := mt ok same
    rw [← headerEq _ _ _ _ root]
    unfold rustHeader
    simp [show (b.decl == b.frame) = false from beq_eq_false_iff_ne.mpr same,
      show (tag w b.decl == "Range" || tag w b.decl == "TypeSwitch") = false by simpa using no]

def pass (order : List Fact) (values : Facts) : Facts :=
  fun a => ((params.zip order).lookup a).any values

theorem passExact (v : Facts) : pass params v = v := by
  funext a
  cases a <;> rfl

def arguments (w : Wire) (l : Links) (ms : List Nat) (i frame : Nat) (b : Binding) : Facts :=
  let path := ancestors w w.length i
  let site := interval w i
  let localVar := fun j => tag w j == "Declaration" && ms.contains j
  let ordered := localVar b.decl
  let own := path.find? fun j => localVar j && !(ids l j).contains i
  let field := path.find? fun j =>
    tag w j == "Field" && ["type","default"].any fun k =>
      (edge l j k).any fun part =>
        (interval w part).1 ≤ site.1 && site.2 ≤ (interval w part).2
  fun
    | .binderHeader => rustHeader w l i frame && b.decl == frame
    | .initializer => some b.decl == own
    | .fileScope => frame == 0
    | .ordered => ordered
    | .after => site.1 ≥ (interval w b.decl).2
    | .declarationName => ordered && site.1 < (interval w b.decl).2 && (ids l b.decl).contains i
    | .fieldInput => field.any fun j => (ids l j).contains b.nameId

def bucket (order : List Fact) (w : Wire) (l : Links) (ms : List Nat)
    (ds : List Binding) (i frame : Nat) : Frame :=
  ds.filterMap fun b =>
    if frame == b.frame then
      some ⟨b.text,0,b.decl,b.nameId,pass order (arguments w l ms i frame b),true⟩
    else none

theorem pointwise {α β : Type} (f g : α → Option β) (xs : List α)
    (eq : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.filterMap_cons,eq a (by simp),ih (fun x h => eq x (by simp [h]))]

theorem same (w l ms ds i frame) (root : Root w) (placed : ∀ b ∈ ds, Placed w b) :
    bucket params w l ms ds i frame = candidates w l ms ds i frame := by
  unfold bucket candidates
  apply pointwise
  intro b mem
  by_cases eq : frame = b.frame
  · subst frame
    simp only [beq_self_eq_true,ite_true,passExact,guard,bind,Option.bind_some,pure]
    congr 2
    funext a
    cases a with
    | binderHeader => exact passHeader root (placed b mem) _ _
    | initializer => apply Bool.eq_iff_iff.mpr; simp only [arguments,beq_iff_eq]; exact eq_comm
    | declarationName =>
      simp only [arguments,ge_iff_le,← decide_not, Nat.not_le]
    | _ => rfl
  · simp [eq,guard,failure]

-- Rust asks for liveness only after a spelling and visibility match.
-- The project projection removes inactive bindings before lookup.
def probe (order : List Fact) (g : Guard) (w : Wire) (l : Links) (ms : List Nat)
    (active : Binding → Bool) (ds : List Binding) (i frame : Nat) (name : String) :=
  ds.findSome? fun b =>
    if frame == b.frame && b.text == name then
      let vs := pass order (arguments w l ms i frame b)
      if g.test vs && active b then some (Candidate.mk b.text 0 b.decl b.nameId vs true) else none
    else none

theorem timing (order g w l ms active ds i frame name) :
    probe order g w l ms active ds i frame name =
      ThorC15Bind.select g name [bucket order w l ms (ds.filter active) i frame] := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    simp only [probe,ThorC15Bind.select,bucket,List.flatten_cons,List.flatten_nil,List.append_nil] at *
    cases ha : active b <;> cases hf : frame == b.frame <;> cases hn : b.text == name <;>
      simp only [List.findSome?_cons,List.filter_cons,ha,hf,hn,List.filterMap_cons,Bool.true_and,
        Bool.false_and,Bool.and_false,Bool.and_true,ite_true,Bool.false_eq_true,ite_false,
        List.find?_cons,ih]
    all_goals split <;> simp_all

open ThorFrontProject in
def run (c : ThorFrontCatalog.Catalog) (f : Nat) (packet : ThorFrontParse.Packet)
    (i frame : Nat) (name : String) := do
  let order ← read source
  let g ← ThorC15Bind.read ThorC15Bind.source
  let p := packet.input
  let w := rows p
  let a := build w w.length
  let l := links p
  return probe order g w l p.mutableRows (enabled c f w) (bindings w a l p.promoted) i frame name

open ThorFrontProject in
theorem scopeResult (c f) (packet : ThorFrontParse.Packet) (i frame name)
    (root : Root (rows packet.input)) :
    run c f packet i frame name = some (search name [locals (index c f packet) i frame]) := by
  simp only [run,decoded,ThorC15Bind.decoded,bind,Option.bind_some,pure,timing]
  rw [same _ _ _ _ _ _ root (fun b h => placement (List.mem_filter.mp h).1)]
  have found := ThorC15Bind.selection name [locals (index c f packet) i frame]
  rw [ThorC15Bind.decoded,Option.map_some] at found
  exact found

def chain (c : ThorFrontCatalog.Catalog) (f : Nat) (p : ThorFrontParse.Packet)
    (i : Nat) (name : String) : List Nat → Option (Option Candidate)
  | [] => some none
  | j::js => do
    let found ← run c f p i j name
    if found.isSome then return found
    chain c f p i name js

open ThorFrontProject in
theorem traverse (c f) (p : ThorFrontParse.Packet) (i name js) (root : Root (rows p.input)) :
    chain c f p i name js = some (search name (js.map (locals (index c f p) i))) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [chain,scopeResult _ _ _ _ _ _ root,bind,Option.bind_some,List.map_cons,search,ih]
    cases ((locals (index c f p) i j).filter (·.spelling == name)).find? eligible <;> rfl

def lookup (c f) (p : ThorFrontParse.Packet) (i name) := do
  let vectors ← ThorC15Index.read ThorC15Index.implementation
  let scopes ← ThorC15Scope.read ThorC15Scope.source
  let frames ← ThorC15Index.scopes vectors scopes (rows p.input) i
  chain c f p i name frames

open ThorFrontProject in
theorem lookupExact {src} (c f) (p : ThorFrontParse.Packet) {i}
    (valid : ThorFrontResolve.valid src (rows p.input)) (site : i < (rows p.input).length) (name) :
    lookup c f p i name = some (nearest (index c f p) i name) := by
  have installed := ThorC15Index.iterate valid site
  simp only [ThorC15Index.decoded,ThorC15Scope.decoded,Option.bind_some] at installed
  simp only [lookup,ThorC15Index.decoded,ThorC15Scope.decoded,bind,Option.bind_some,installed,
    traverse _ _ _ _ _ _ (ThorC15Index.root valid)]
  exact congrArg some (by
    change search _ _ = query (rows p.input) i _ _
    simp only [query,compressed (ordered valid) site site site])

end ThorC15Lookup
