import ThorOrigins

/- The inputs to this judgment are a fixed host profile and directory
   listings with bytes. File membership is supplied by the filesystem.
   Activity, header edges, signatures, slot identities, edits and operations
   are derived here. There is no compiler AST or compiler-provided map. -/
namespace ThorPackage
open ThorInput

structure Config where
  root : Bytes
  project : Bytes
  system : Bytes
  arch : Bytes

structure File where
  dir : Bytes
  stem : Bytes
  native : Bool
  raw : Bytes
  selected : Bool
  deriving DecidableEq, Repr

structure Output where
  path : Bytes
  raw : Bytes

def join (a b : Bytes) := if a.isEmpty then b else a ++ [47] ++ b
def File.dst (f : File) := join f.dir (f.stem ++ word ".odin")
def File.src (f : File) := join f.dir (f.stem ++ word (if f.native then ".odin" else ".thor"))

def systems := ["darwin","windows","linux","freebsd","openbsd","netbsd","wasi",
  "js","orca","freestanding"].map word
def arches := ["amd64","i386","arm32","arm64","wasm32","wasm64p32","riscv64"].map word

def fileEnabled (c : Config) (f : File) : Bool :=
  match (f.stem.splitOn 95).reverse with
  | a::b::_ =>
    if systems.contains a then a == c.system && (!arches.contains b || b == c.arch)
    else if arches.contains a then a == c.arch && (!systems.contains b || b == c.system)
    else true
  | _ => true

-- A comma separates alternatives. Within one alternative, a positive
-- list restricts its own axis only, and a negative always excludes.
def groupEnabled (c : Config) (items : List Bytes) : Option Bool := do
  let words := items.filter (!·.isEmpty)
  guard (!words.isEmpty)
  let positive := words.filter (fun t => t.head? != some 33)
  let negative := (words.filter (fun t => t.head? == some 33)).map List.tail
  guard ((positive ++ negative).all (fun tag => systems.contains tag || arches.contains tag))
  return (!negative.contains c.arch && !negative.contains c.system &&
    (!(positive.any systems.contains) || positive.contains c.system) &&
    (!(positive.any arches.contains) || positive.contains c.arch))

def selector (c : Config) (arg : Bytes) : Option Bool := do
  let groups := (arg.map (fun t => if t == 9 then 32 else t)).splitOn 44
  return (← groups.mapM (fun group => groupEnabled c (group.splitOn 32))).any id

-- Header selection is shared with the packet reader and directory
-- discovery. Keep byte positions and multiplicity, even for equal tags.
structure FileTags where
  enabled : Bool := true
  visibility : Option Bool := none -- some true is file-private
  projects : List Bool := []
  offset : Nat := 0
  lines : List Bytes := []
  selection : List (Nat × Nat) := []
  deriving DecidableEq, Repr

def FileTags.active (tags : FileTags) :=
  tags.enabled && (tags.projects.isEmpty || tags.projects.any id)

def tagSpace (n : Nat) := n == 32 || n == 9 || n == 13
def cleanTag (line : Bytes) := (line.reverse.dropWhile tagSpace).reverse

def projectMatch (project arg : Bytes) :=
  project.isEmpty || (arg.splitOn 44).any fun group =>
    let words := (group.map fun x => if tagSpace x then 32 else x).splitOn 32
    words.all fun w => w.isEmpty || if w.head? == some 33 then project != w.tail else w == project

structure Tag where
  enabled : Bool := true
  visibility : Option Bool := none
  project : Option Bool := none
  selected : Bool := false
  deriving DecidableEq

def tagRule (c : Config) (testing : Bool) (line : Bytes) : Option Tag := do
  let tag := cleanTag line
  if tag == word "#+test" then return {enabled := testing,selected := true}
  if tag == word "#+ignore" then return {enabled := false}
  if (word "#+build ").isPrefixOf tag || (word "#+build\t").isPrefixOf tag then
    let args := tag.drop 8
    let ignore := (args.map fun n => if n == 44 || tagSpace n then 32 else n).splitOn 32
    let enabled ← if ignore.contains (word "ignore") then some false else selector c args
    return {enabled,selected := tag[7]? == some 32}
  if (word "#+build-project-name ").isPrefixOf tag then
    -- Directory discovery has no project name. Refuse to guess a match.
    guard (!c.project.isEmpty)
    return {project := some (projectMatch c.project (tag.drop (word "#+build-project-name ").length))}
  if tag == word "#+private file" then return {visibility := some true}
  if tag == word "#+private package" || tag == word "#+private" then return {visibility := some false}
  guard (tag == word "#+lazy" || tag == word "#+no-instrumentation" ||
    (word "#+vet ").isPrefixOf tag || (word "#+feature ").isPrefixOf tag)
  return {}

def prependTag (pos : Nat) (line : Bytes) (rule : Tag) (rest : FileTags) : FileTags :=
  { enabled := rule.enabled && rest.enabled
    visibility := rest.visibility <|> rule.visibility
    projects := rule.project.toList ++ rest.projects
    lines := line :: rest.lines, offset := rest.offset
    selection := if rule.selected then (pos,pos+line.length)::rest.selection else rest.selection }

def readTags (c : Config) (testing : Bool) : Nat → Nat → Bytes → Option FileTags
  | 0,_,_ => none
  | fuel+1,pos,raw => do
    if !(word "#+").isPrefixOf raw then return {offset := pos}
    let line := raw.takeWhile (· != 10)
    let width := line.length+1
    guard (width ≤ raw.length)
    let rule ← tagRule c testing line
    let rest ← readTags c testing fuel (pos+width) (raw.drop width)
    return prependTag pos line rule rest

def headerLines (c : Config) : Nat → Bytes → Option (Bool × Nat)
  | 0, _ => none
  | n+1, raw => do
    if !(word "#+").isPrefixOf raw then return (true,0)
    let line := raw.takeWhile (· != 10)
    let tag := line.takeWhile (· != 13)
    guard (tag == line || line == tag ++ [13])
    let keep ← if tag == word "#+ignore" || tag == word "#+test" then some false
      else do
        guard ((word "#+build ").isPrefixOf tag)
        selector c (tag.drop 8)
    let (rest,skip) ← headerLines c n (raw.drop (line.length+1))
    return (keep && rest, line.length+1+skip)

def classify (c : Config) (f : File) : Option (Bool × Nat) := do
  guard (!f.stem.isEmpty && f.stem.all part && !f.stem.any (fun x => 65 ≤ x && x ≤ 90))
  if !fileEnabled c f then return (false,0)
  headerLines c (f.raw.length+1) f.raw

theorem inactive_suffix {c f} (off : fileEnabled c f = false) {skip}
    (h : classify c f = some (true,skip)) : False := by
  simp [classify,off,Option.bind_eq_some_iff] at h

structure Edge where
  alias : Option Bytes
  folder : Bytes
  token : Token
  star : Option Token
  blank : Option Token
  slash : Option Token
  selected : Tokens
  deriving Repr

def Edge.selects (e : Edge) := e.star.isSome || e.slash.isSome
def Edge.includes (e : Edge) (n : Bytes) := e.star.isSome || e.selected.any (·.text == n)

def selections : Tokens → Option (Tokens × Tokens)
  | t::sep::ts => do
    guard (identifier t.text)
    if sep.text == [59] then return ([t],ts)
    guard (sep.text == [44])
    let (more,rest) ← selections ts
    return (t::more,rest)
  | _ => none

structure Asset where
  key : Bytes
  op : Bytes
  algorithm : Option Bytes
  path : Bytes
  token : Token
  deriving Repr

structure Constant where
  name : Token
  values : Tokens
  deriving Repr

structure Header where
  pkg : Bytes
  imports : List Edge := []
  opened : List Bytes := []
  assets : List Asset := []
  data : List Constant := []
  deriving Repr

def pathText (t : Token) : Option Bytes := do
  guard (t.text.head? == some 34 && t.text.getLast? == some 34 && t.text.length > 2)
  let path := t.text.tail.take (t.text.length-2)
  guard ((path.splitOn 47).all fun k =>
    !k.isEmpty && k != [46] && k != [46,46] && k.all (fun x => part x || [45,46].contains x))
  return path

def prefixDecls (f : File) : Nat → Tokens → Header → Option (Header × Tokens)
  | 0, _, _ => none
  | _+1, [], h => some (h,[])
  | n+1, t::ts, h => do
    if t.text == word "import" then
      guard (!f.native && h.data.isEmpty && h.assets.isEmpty && h.opened.isEmpty)
      let a::r := ts | none
      let star := a.text == [42]
      let blank := a.text == [95]
      let (alias,token,r) ← if identifier a.text || blank || star then do
        let b::rest := r | none
        pure (if star then none else some a.text,b,rest)
      else pure (none,a,r)
      let folder ← pathText token
      let sep::rest := r | none
      let slash := sep.text == [47]
      guard ((!blank || slash) && (!slash || !star))
      let (picked,tail) ← if slash then selections rest else do pure ([],← pop [59] r)
      let edge := Edge.mk alias (join f.dir folder) token (if star then some a else none)
        (if blank then some a else none) (if slash then some sep else none) picked
      prefixDecls f n tail {h with imports := h.imports ++ [edge]}
    else if t.text == word "using" then
      guard (!f.native && h.data.isEmpty && h.assets.isEmpty)
      let a::r := ts | none
      guard (identifier a.text && !h.opened.contains a.text)
      prefixDecls f n (← pop [59] r) {h with opened := h.opened ++ [a.text]}
    else if let some r := op 58 62 ts then
      guard (!f.native && identifier t.text)
      let (values,tail) ← constantData r
      prefixDecls f n (← pop [59] tail) {h with data := h.data ++ [⟨t,values⟩]}
    else if let some (hash::func::openTok::token::rest) := op 58 58 ts then
      if hash.text != [35] then return (h,t::ts)
      guard (!f.native && h.data.isEmpty && identifier t.text && hash.pos+1 == func.pos &&
        openTok.text == [40] &&
        [word "load",word "exists",word "load_directory",word "load_hash"].contains func.text)
      let (algorithm,rest) ← if func.text == word "load_hash" then do
        let alg::tail ← pop [44] rest | none
        let value ← pathText alg
        guard (value.all part)
        pure (some value,tail)
      else pure (none,rest)
      let item := Asset.mk t.text func.text algorithm (← pathText token) token
      prefixDecls f n (← pop [59] (← pop [41] rest)) {h with assets := h.assets ++ [item]}
    else return (h,t::ts)

structure Decl where
  name : Bytes
  params : List Ty
  result : Bool
  position : Nat
  deriving DecidableEq, Repr

def skipBody : Tokens → Nat → Option Tokens
  | [], _ => none
  | t::ts, depth =>
    if t.text == [125] then
      if depth == 0 then pop [59] ts else skipBody ts (depth-1)
    else skipBody ts (if t.text == [123] then depth+1 else depth)

def heads (native : Bool) : Nat → Tokens → Option (List Decl)
  | _, [] => some []
  | 0, _::_ => none
  | n+1, t::ts => do
    guard (identifier t.text)
    let r ← pop (word "proc") (← op 58 58 ts)
    let (env,r) ← params native r.length (← pop [40] r) [] []
    let arrow := op 45 62 r
    let rest ← if let some rem := arrow then pop (word "int") rem else some r
    let more ← skipBody (← pop [123] rest) 0
    return ⟨t.text,env.reverse.map Local.ty,arrow.isSome,t.pos⟩ :: (← heads native n more)

structure Unit where
  file : File
  header : Header
  decls : List Decl
  tokens : Tokens
  code : Tokens
  deriving Repr

def inspect (c : Config) (f : File) : Option (Option Unit) := do
  let (on,skip) ← classify c f
  guard (on == f.selected)
  if !on then return none
  let ts ← scan (f.raw.drop skip) skip [] []
  let p::r ← pop (word "package") ts | none
  guard (identifier p.text && ((p.text == word "main") == f.dir.isEmpty))
  guard (!ts.any fun t => t.text == word "type_of" || t.text == word "len" ||
    (word "__thor_").isPrefixOf t.text)
  let (h,code) ← prefixDecls f ts.length (← pop [59] r) {pkg := p.text}
  let ds ← heads f.native code.length code
  return some ⟨f,h,ds,ts,code⟩

def Unit.names (u : Unit) := u.decls.map Decl.name ++ u.header.assets.map Asset.key ++
  u.header.data.map (·.name.text)
def members (us : List Unit) (dir : Bytes) := us.filter (fun u => u.file.dir == dir)
def aliases (us : List Unit) (u : Unit) : Option (List (Bytes × Bytes)) :=
  u.header.imports.mapM fun edge => do
    let v::_ := members us edge.folder | none
    return (edge.alias.getD v.header.pkg,edge.folder)

def unique (names : List Bytes) := decide names.Nodup

def visible (u : Unit) (pair : Bytes × Bytes) (n : Bytes) :=
  u.header.opened.contains pair.1 ||
    u.header.imports.any fun e => e.folder == pair.2 && e.includes n

def consistent (us : List Unit) (u : Unit) : Bool := Id.run do
  let peers := members us u.file.dir
  let some links := aliases us u | return false
  let names := links.map Prod.fst
  let locals := peers.flatMap Unit.names
  let promoted := links.flatMap fun l =>
    ((members us l.2).flatMap Unit.names).filter (visible u l)
  let valid := u.header.imports.all fun e =>
    let available := (members us e.folder).flatMap Unit.names
    unique (e.selected.map Token.text) && e.selected.all (fun t => available.contains t.text)
  return peers.all (fun v => v.header.pkg == u.header.pkg) &&
    unique (locals ++ names ++ promoted) && unique (links.map Prod.snd) &&
    (valid && u.header.opened.all (names.contains ·)) &&
    (u.file.dir.isEmpty || us.any fun v => v.header.imports.any (·.folder == u.file.dir))

def closed (us : List Unit) :=
  us.all (consistent us) && us.any fun u => u.file.dir.isEmpty &&
    u.decls.any (fun d => d.name == word "main" && d.params.isEmpty && !d.result)

theorem same_package {us u v} (ok : closed us = true) (hu : u ∈ us)
    (hv : v ∈ members us u.file.dir) : v.header.pkg = u.header.pkg := by
  simp only [closed,Bool.and_eq_true,List.all_eq_true] at ok
  have h := ok.1 u hu
  unfold consistent at h
  simp only [Id.run, pure] at h
  split at h
  · simp only [Bool.and_eq_true,List.all_eq_true] at h
    exact beq_iff_eq.mp (h.1.1.1.1 v hv)
  · contradiction

-- A binding carries its defining path and declaration offset independently
-- of both its local spelling and its type. Imported members from different
-- directories therefore remain distinct even when all signatures coincide.
structure Binding where
  spelling : Bytes
  owner : Bytes
  decl : Decl
  deriving Repr

def exports (us : List Unit) (dir qualifier : Bytes) : List Binding :=
  (members us dir).flatMap fun u => u.decls.map fun d =>
    ⟨qualifier ++ d.name,u.file.src,d⟩

def scope (us : List Unit) (u : Unit) (ns : List (Bytes × Bytes)) :=
  exports us u.file.dir [] ++ ns.flatMap fun pair =>
    exports us pair.2 (pair.1 ++ [46]) ++
      (exports us pair.2 []).filter (fun b => visible u pair b.spelling)

def fits (params : List Ty) (b : Binding) :=
  b.decl.result && decide (b.decl.params = params)

def signatures (bs : List Binding) : Signatures :=
  ⟨(bs.filter (fits [.int])).map Binding.spelling,
   (bs.filter (fits [.cell,.slice])).map Binding.spelling⟩

theorem resolved {bs : List Binding} {name shape} (uniqueNames : unique (bs.map Binding.spelling) = true)
    (h : name ∈ (bs.filter (fits shape)).map Binding.spelling) :
    ∃ b ∈ bs, b.spelling = name ∧ b.decl.result = true ∧ b.decl.params = shape ∧
      ∀ other ∈ bs, other.spelling = name → other = b := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  simp [List.mem_filter, fits] at hb
  have nd : (bs.map Binding.spelling).Nodup := of_decide_eq_true uniqueNames
  refine ⟨b,hb.1,rfl,hb.2.1,hb.2.2,?_⟩
  intro other ho eq
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ho
  obtain ⟨j,hj,hb'⟩ := List.mem_iff_getElem.mp hb.1
  have e : (bs.map Binding.spelling)[i]'(by simpa) =
      (bs.map Binding.spelling)[j]'(by simpa) := by simp [hb',eq]
  have ij := nd.getElem_inj.mp e
  subst i
  exact hb'

-- The only dotted production is a call through a known import. It cannot
-- introduce a variable or stand for a promoted field of a local record.
def qualify (names : List Bytes) : Tokens → Option Tokens
  | [] => some []
  | a::dot::b::rest => do
    if dot.text == [46] then
      guard (names.contains a.text && identifier b.text && (pop [40] rest).isSome)
      return ⟨a.text ++ [46] ++ b.text,a.pos⟩ :: (← qualify names rest)
    return a :: (← qualify names (dot::b::rest))
  | ts => some ts

def binder : Operation → Option Bytes
  | .param n _ | .init n .. | .constantSlice n .. | .copySlice n .. | .sectionOf n .. => some n
  | _ => none

structure Plan where
  unit : Unit
  links : List Binding
  globals : List (Bytes × Constant)
  qualified : Tokens
  procedures : List Procedure
  deriving Repr

def agrees (p : Procedure) (d : Decl) : Bool :=
  p.name == d.name && p.position == d.position && p.hasResult == d.result &&
  decide (p.events.filterMap (fun e => match e.op with
    | .param _ ty => some ty
    | _ => none) = d.params)

def soundPlan (p : Plan) : Bool :=
  unique (p.links.map Binding.spelling) && checkedFile p.procedures &&
    p.procedures.length == p.unit.decls.length &&
    (p.procedures.zip p.unit.decls).all (fun x => agrees x.1 x.2) &&
    p.procedures.all fun proc => proc.events.all fun e =>
      e.calls.scalar.all ((signatures p.links).scalar.contains ·) &&
      e.calls.writer.all ((signatures p.links).writer.contains ·)

def prepare (us : List Unit) (u : Unit) : Option Plan := do
  let ns ← aliases us u
  let links := scope us u ns
  let reserved := ns.map Prod.fst
  let ts ← qualify (reserved.filter (· != [95])) u.code
  let globals := (members us u.file.dir).flatMap fun peer =>
    peer.header.data.map (peer.file.src, ·)
  let ps ← declarations u.file.native (globals.map (·.2.name)) (ts.length+1) ts [] (signatures links)
  guard (ps.all fun p => p.events.all fun e => !(binder e.op).any reserved.contains)
  let plan := Plan.mk u links globals ts ps
  guard (soundPlan plan)
  return plan

theorem typed {p : Plan} (ok : soundPlan p = true) {proc e}
    (hp : proc ∈ p.procedures) (he : e ∈ proc.events) :
    (∀ t ∈ operands e.op, Integer e.locals e.calls t) ∧
    (∀ f ∈ e.calls.scalar, ∃ b ∈ p.links, b.spelling = f ∧ b.decl.params = [.int]) ∧
    (∀ f ∈ e.calls.writer, ∃ b ∈ p.links, b.spelling = f ∧ b.decl.params = [.cell,.slice]) := by
  simp only [soundPlan, Bool.and_eq_true, checkedFile, List.all_eq_true] at ok
  have good := ok.1.1.1.2 proc hp e he
  have calls := ok.2 proc hp e he
  simp only [checkedEvent,Bool.and_eq_true,List.all_eq_true] at good
  refine ⟨fun t h => integer_sound (good.1 t h),?_,?_⟩
  · intro f hf
    have a : f ∈ (p.links.filter (fits [.int])).map Binding.spelling :=
      List.contains_iff_mem.mp (calls.1 f hf)
    obtain ⟨b,m,eq,_,ty,_⟩ := resolved ok.1.1.1.1 a
    exact ⟨b,m,eq,ty⟩
  · intro f hf
    have a : f ∈ (p.links.filter (fits [.cell,.slice])).map Binding.spelling :=
      List.contains_iff_mem.mp (calls.2 f hf)
    obtain ⟨b,m,eq,_,ty,_⟩ := resolved ok.1.1.1.1 a
    exact ⟨b,m,eq,ty⟩

-- Directory selection is relative to the provided root. A relative edge
-- strictly descends and the closure check requires every non-root member
-- to have a parent. No extra package may be offered as an implicit provider.
structure Book where
  units : List Unit
  plans : List Plan

def read (c : Config) (fs : List File) : Option Book := do
  guard (systems.contains c.system && arches.contains c.arch &&
    unique (fs.map File.dst) && !c.project.isEmpty &&
    c.project.all (fun x => part x || x == 45) &&
    !c.root.isEmpty && c.root.all (fun x => 32 ≤ x && x ≤ 126 && x != 34 && x != 92))
  let us := (← fs.mapM (inspect c)).filterMap id
  guard (closed us)
  let plans ← us.mapM (prepare us)
  return ⟨us,plans⟩

def located (c : Config) (u : Unit) (asset : Asset) :=
  join c.root (join u.file.dir asset.path)

def resources (c : Config) (b : Book) : List (Bytes × Bytes) :=
  b.units.flatMap fun u => u.header.assets.map (fun a => (a.op, located c u a))

def replaceQuoted (tok : Token) (value : Bytes) : Edit :=
  ⟨tok.pos,tok.pos + tok.text.length,34 :: value ++ [34]⟩

def modulePath (c : Config) (e : Edge) := word "__thor_project:" ++ join c.project e.folder

def headerEdits (c : Config) (u : Unit) (pre : Bytes) : List Edit :=
  u.header.imports.flatMap (fun e =>
    let before := match e.star, e.blank, e.slash with
      | some t, _, _ => [Edit.mk t.pos (t.pos+1) [10]]
      | _, some t, some s => [Edit.mk t.pos (t.pos+1) (pre ++ word "import_" ++ decimal s.pos)]
      | _, _, _ => []
    let after := match e.slash,e.selected.getLast? with
      | some s,some t => [Edit.mk s.pos (t.pos+t.text.length) [10]]
      | _, _ => []
    before ++ [replaceQuoted e.token (modulePath c e)] ++ after) ++
  u.header.assets.map (fun a => replaceQuoted a.token (located c u a)) ++
  u.header.data.flatMap (fun data =>
    let t := data.name
    let rest := u.tokens.dropWhile (·.pos ≤ t.pos)
    ⟨t.pos,t.pos,word "@(rodata)\n"⟩::eraseMarkers (rest.take 2))

def imported (pre : Bytes) (i : Nat) := pre ++ word "import_" ++ decimal i

-- At this point every call in the body has been resolved. Qualified
-- references and lexically shadowed non-call occurrences stay untouched.
def callEdits (names : List (Bytes × Bytes)) : Bool → Tokens → List Edit
  | dot, t::o::ts =>
    let more := callEdits names (t.text == [46]) (o::ts)
    if dot || o.text != [40] then more else
    match names.lookup t.text with
    | some alias => ⟨t.pos,t.pos,alias ++ [46]⟩::more
    | none => more
  | _, _ => []

def validator (pre : Bytes) (choice : Edge × Nat) (t : Token) : Bytes × Bytes :=
  let key := decimal t.pos
  let text := word "\n@(private=\"file\", init)\n" ++ pre ++ word "validate_import_" ++ key ++
    word " :: proc \"contextless\" () { checked :: " ++ imported pre choice.2 ++
    [46] ++ t.text ++ word " }\n"
  (key,text)

def spell (c : Config) (p : Plan) (salt : Bytes) : Option Bytes := do
  let u := p.unit
  if u.file.native then return u.file.raw
  guard (salt.length == 12 && salt.all (fun x => digit x || (97 ≤ x && x ≤ 102)))
  let pre := word "__thor_" ++ salt ++ [95]
  let path := join c.root u.file.src
  let choices := (u.header.imports.filter Edge.selects).zipIdx
  let names := choices.flatMap fun e =>
    p.links.filterMap fun b =>
      if b.spelling == b.decl.name && e.1.includes b.spelling &&
          (b.owner.splitOn 47).dropLast == e.1.folder.splitOn 47 then some (b.spelling,imported pre e.2)
      else none
  let checks := choices.flatMap (fun e => e.1.selected.map (validator pre e))
  let extra := (orderedText checks).flatMap Prod.snd
  let imports := choices.map fun e => (imported pre e.2,modulePath c e.1)
  let generated ← p.procedures.mapM (edits u.file.raw path pre names p.qualified)
  let patches := generated.flatten
  -- A selected call inside a bound has moved into the helper definition.
  -- Its replacement there is part of the helper's checked body.
  let calls := (callEdits names false u.code).filter fun edit =>
    !(patches.any fun patch => patch.start < edit.start && edit.start < patch.stop)
  let statics := promotions p.procedures
  let markers := combine u.tokens.length calls
    (combine u.tokens.length statics (eraseMarkers u.code))
  let pieces := combine (patches.length+markers.length) patches markers
  let text ← applyEdits u.file.raw 0 (headerEdits c u pre ++ pieces)
  let feature := if u.header.opened.isEmpty then [] else word "#+feature using-stmt\n"
  let includeMeta := !u.header.data.isEmpty || p.procedures.any needsMeta
  let builtin := includeMeta && (!u.header.opened.isEmpty || choices.any (·.1.star.isSome))
  let metaLine := if includeMeta then word "\nimport " ++ pre ++ word "meta \"base:intrinsics\"\n" else []
  let builtLine := if builtin then word "\nimport " ++ pre ++ word "builtin \"base:builtin\"\n" else []
  let modules := if patches.isEmpty then imports else
    (pre ++ word "sequence", word "__thor_runtime:sequence")::imports
  let lines := (orderedText modules).flatMap fun e =>
    word "\nimport " ++ e.1 ++ [32,34] ++ e.2 ++ [34,10]
  return feature ++ text ++ extra ++ defaultText pre p.procedures ++ metaLine ++ builtLine ++ lines

-- Only a private suffix may be proposed. It cannot enter read,
-- resolve, classify or prepare, or change which imports are expected.
abbrev Hint := Bytes

def renderFile (c : Config) (b : Book) (f : File) (hint : Hint) : Option Bytes := do
  let (on,_) ← classify c f
  guard (on == f.selected)
  if !on then return f.raw
  let plan ← b.plans.find? (fun p => decide (p.unit.file = f))
  spell c plan hint

def covers (c : Config) (b : Book) (fs : List File) (out : List Output)
    (hints : List Hint) : Bool :=
  fs.length == out.length && out.length == hints.length &&
    (fs.zip (out.zip hints)).all fun (f,o,h) =>
      f.dst == o.path && decide (renderFile c b f h = some o.raw)

def slots (p : Plan) : Bool :=
  p.procedures.all fun proc => proc.events.all fun e => decide (e.locals.map Local.id).Nodup

-- Every spelling in a frame resolves to a slot. Distinct live bindings
-- cannot grant write access to a protected slot, even with shadowing.
theorem protected_slot {p : Plan} (ok : slots p = true) {proc e x}
    (hp : proc ∈ p.procedures) (he : e ∈ proc.events)
    (hx : x ∈ e.locals) (ro : x.writable = false) (i : Term) :
    writable e.locals (.localRef x.id) = false ∧
    writable e.locals (.subscript x.id i) = false ∧
    replaceable e.locals x.id = false ∧ sourceSlice e.locals x.id = false := by
  simp only [slots,List.all_eq_true,decide_eq_true_eq] at ok
  have nd := ok proc hp e he
  have same : ∀ y ∈ e.locals, y.id = x.id → y.writable = false := by
    intro y hy eq
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    have h : (e.locals.map Local.id)[i]'(by simpa) =
        (e.locals.map Local.id)[j]'(by simpa) := by simpa
    have ij := nd.getElem_inj.mp h
    subst i
    exact ro
  simp [writable,replaceable,sourceSlice,List.any_eq_false]
  all_goals grind

def fresh (u : Unit) := u.tokens.all (fun t => !(word "__thor_").isPrefixOf t.text)

theorem disjoint {u : Unit} (ok : fresh u = true) {t} (mem : t ∈ u.tokens) (rest : Bytes) :
    t.text ≠ word "__thor_" ++ rest := by
  have h := List.all_eq_true.mp ok t mem
  intro e
  have eq : (word "__thor_").isPrefixOf t.text = true :=
    List.isPrefixOf_iff_prefix.mpr ⟨rest,e.symm⟩
  simp [eq] at h

def linked (b : Book) : Bool :=
  b.plans.all fun p =>
    slots p && fresh p.unit && p.links.all (fun l => b.units.any fun u =>
      l.owner == u.file.src && u.decls.contains l.decl) &&
    p.procedures.all (fun proc => proc.events.all fun e =>
      !e.positions.isEmpty && e.positions.all fun pos => pos < p.unit.file.raw.length && p.unit.tokens.any (·.pos == pos))

theorem frame {b : Book} (ok : linked b = true) {p} (hp : p ∈ b.plans) :
    slots p = true ∧ fresh p.unit = true := by
  simp only [linked,Bool.and_eq_true,List.all_eq_true] at ok
  exact (ok p hp).1.1

theorem origin {b : Book} (ok : linked b = true) {p l} (hp : p ∈ b.plans) (hl : l ∈ p.links) :
    ∃ u ∈ b.units, l.owner = u.file.src ∧ l.decl ∈ u.decls := by
  simp [linked,List.all_eq_true,List.any_eq_true] at ok
  exact (ok p hp).1.2 l hl

theorem positioned {b : Book} (ok : linked b = true) {p proc e}
    (hp : p ∈ b.plans) (hproc : proc ∈ p.procedures) (he : e ∈ proc.events) :
    e.positions ≠ [] := by
  simp [linked,List.all_eq_true] at ok
  exact ((ok p hp).2 proc hproc e he).1

theorem located_token {b : Book} (ok : linked b = true) {p proc e pos}
    (hp : p ∈ b.plans) (hproc : proc ∈ p.procedures) (he : e ∈ proc.events)
    (hpos : pos ∈ e.positions) :
    pos < p.unit.file.raw.length ∧ ∃ t ∈ p.unit.tokens, t.pos = pos := by
  simp [linked,List.all_eq_true,List.any_eq_true] at ok
  exact ((ok p hp).2 proc hproc e he).2 pos hpos

-- Distinguish unsupported syntax or helper shapes from a bad candidate.
-- Feasibility depends only on the source, using a fixed trial suffix.
def supported (c : Config) (b : Book) :=
  b.plans.all fun p => (spell c p (List.replicate 12 48)).isSome

def check (c : Config) (fs : List File) (out : List Output) (hints : List Hint)
    (observed : List (Bytes × Bytes)) : Bool :=
  match read c fs with
  | none => false
  | some b => closed b.units && linked b && b.plans.all soundPlan &&
      decide (resources c b = observed) && covers c b fs out hints

theorem coverage {c b fs out hints} (ok : covers c b fs out hints = true) :
    fs.length = out.length ∧ out.length = hints.length ∧
    ∀ f o h, (f,o,h) ∈ fs.zip (out.zip hints) →
      f.dst = o.path ∧ renderFile c b f h = some o.raw := by
  simp [covers,List.all_eq_true] at ok
  exact ⟨ok.1.1,ok.1.2,fun f o h mem => ok.2 f o h mem⟩

theorem retained {c b f h k} (off : classify c f = some (false,k))
    (inactive : f.selected = false) : renderFile c b f h = some f.raw := by
  simp [renderFile,off,inactive,guard]

theorem package_checked {c fs out hints observed} (ok : check c fs out hints observed = true) :
    ∃ b, read c fs = some b ∧ closed b.units = true ∧ linked b = true ∧
      (∀ p ∈ b.plans, soundPlan p = true) ∧
      resources c b = observed ∧ covers c b fs out hints = true := by
  unfold check at ok
  split at ok
  · contradiction
  · rename_i b hb
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    exact ⟨b,hb,ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩

-- Eliminate a successful check at any active output pair. Both the
-- actual source bytes (not just a pathname) and the exact Odin image are
-- tied to the same plan whose events and destinations we can now use.
theorem active_image {c fs out hints observed} (ok : check c fs out hints observed = true)
    {b : Book} (parse : read c fs = some b) {f o h}
    (pair : (f,o,h) ∈ fs.zip (out.zip hints)) (active : f.selected = true) :
    f.dst = o.path ∧ ∃ p ∈ b.plans, p.unit.file = f ∧ soundPlan p = true ∧
      slots p = true ∧ fresh p.unit = true ∧ spell c p h = some o.raw := by
  obtain ⟨book,hb,_,links,plans,_,images⟩ := package_checked ok
  rw [parse] at hb
  cases hb
  obtain ⟨path,r⟩ := (coverage images).2.2 f o h pair
  unfold renderFile at r
  cases sel : classify c f with
  | none => simp [sel] at r
  | some choice =>
    obtain ⟨on,offset⟩ := choice
    cases on with
    | false =>
      simp [sel,active,guard] at r
      cases r
    | true =>
      simp [sel,active,guard,Option.bind_eq_some_iff] at r
      obtain ⟨p,found,image⟩ := r
      have member := List.mem_of_find?_eq_some found
      have eq := List.find?_some found
      have shape := frame links member
      exact ⟨path,p,member,of_decide_eq_true eq,plans p member,shape.1,shape.2,image⟩

theorem destinations {c fs out hints observed} (ok : check c fs out hints observed = true)
    {b : Book} (parse : read c fs = some b) {p proc e left right}
    (hp : p ∈ b.plans) (member : proc ∈ p.procedures) (present : e ∈ proc.events)
    (writes : e.op = .assign left right) :
    left ≠ [] ∧ left.length = right.length ∧ ∀ t ∈ left, writable e.locals t = true := by
  obtain ⟨book,hb,_,_,plans,_⟩ := package_checked ok
  rw [parse] at hb
  cases hb
  have pass := plans p hp
  simp only [soundPlan,Bool.and_eq_true,checkedFile,List.all_eq_true] at pass
  have good := pass.1.1.1.2 proc member e present
  simp [checkedEvent,writes,List.all_eq_true] at good
  exact ⟨good.2.1.1,good.2.1.2,good.2.2⟩

-- Changing output or fresh-name witnesses can never select a different
-- typed operation trace, lexical environment or set of observed resources.
theorem determines {c fs out hints observed out' hints' observed'}
    (a : check c fs out hints observed = true)
    (b : check c fs out' hints' observed' = true) :
    observed = observed' ∧ ∃ book, read c fs = some book ∧
      covers c book fs out hints = true ∧ covers c book fs out' hints' = true := by
  obtain ⟨x,hx,_,_,_,e,one⟩ := package_checked a
  obtain ⟨y,hy,_,_,_,f,two⟩ := package_checked b
  rw [hx] at hy
  cases hy
  exact ⟨e.symm.trans f,x,hx,one,two⟩

end ThorPackage
