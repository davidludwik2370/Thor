import P3Transfer

/- Consequences of the standalone contract. The command inspected by the
   native reader is determined by the source settings and physical files.
   Prove that the adapter retains each explicitly selected collection,
   even if its name collides with a generated root. -/
namespace Production.Odin
open PartC Collections ThorShipReads
set_option autoImplicit false

theorem selectedIff {xs : Roots} {key value : String} :
    (key,value) ∈ unique xs ↔ xs.lookup key = some value := by
  simp only [unique,List.mem_filterMap,Option.map_eq_some_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,hit,rfl,rfl⟩
    exact hit
  · intro h
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp h
    exact ⟨key,List.mem_eraseDups.mpr (by rw [eq]; simp),value,h,rfl,rfl⟩

def userKey (o : Options) (k : String) : Prop :=
  k ≠ "thor" ∨ (o.flags.filterMap Argv.collection).any (fun kv => kv.1 == "thor") = true

def translatedRoots (o : Options) (lib : String) : Roots :=
  (unique o.collections).map fun pair =>
    if pair.1 == "thor" && !(o.flags.filterMap Argv.collection).any (fun kv => kv.1 == "thor")
    then ("thor",lib) else pair

private theorem explicitMember {o : Options} {k v lib : String} (key : userKey o k) :
    (k,v) ∈ translatedRoots o lib ↔ o.collections.lookup k = some v := by
  rw [← selectedIff,translatedRoots,List.mem_map]
  constructor
  · rintro ⟨⟨name,x⟩,mem,eq⟩
    split at eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rcases key with ne | yes
      · exact (ne rfl).elim
      · rename_i conflict
        simp [yes] at conflict
    · rw [← eq]; exact mem
  · intro mem
    refine ⟨(k,v),mem,?_⟩
    rcases key with ne|custom
    · simp [ne]
    · simp [custom]

theorem keepsExplicit {o : Options} {k v : String} (key : userKey o k)
    (hit : o.collections.lookup k = some v) (lib dir : String) :
    (supplied o lib dir).lookup k = some v := by
  have member : (k,v) ∈ translatedRoots o lib := (explicitMember key).mpr hit
  change (standard (translatedRoots o lib) lib dir).lookup k = some v
  rw [compatible member]
  cases h : (translatedRoots o lib).lookup k with
  | none =>
    have wrong := List.lookup_eq_none_iff.mp h _ member
    simp at wrong
  | some other =>
    obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp h
    have also := (explicitMember (lib := lib) (v := other) key).mp (by rw [eq]; simp)
    exact also.symm.trans hit

-- No third fresh key can be introduced. Any unrecognized mapping
-- must be one of the two generated roots or the built-in Thor runtime.
theorem origin {o : Options} {k v lib dir : String} (mem : (k,v) ∈ supplied o lib dir) :
    let rs := translatedRoots o lib
    (k = fresh (install rs runtime lib) project ∧ v = dir) ∨
    (k = fresh rs runtime ∧ v = lib) ∨
    (k = "thor" ∧ v = lib ∧ ¬userKey o k) ∨
    o.collections.lookup k = some v := by
  change (k,v) ∈ standard (translatedRoots o lib) lib dir at mem
  simp only [standard,install,List.mem_cons,Prod.mk.injEq] at mem
  rcases mem with projectKey|runtimeKey|existing
  · exact .inl projectKey
  · exact .inr (.inl runtimeKey)
  · rw [translatedRoots,List.mem_map] at existing
    obtain ⟨⟨name,x⟩,hit,eq⟩ := existing
    refine .inr (.inr ?_)
    split at eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      left; simp_all [userKey]
    · exact .inr (selectedIff.mp (eq ▸ hit))

-- Selection censors certain -file and -build-mode flags. No collection
-- flag can be among them, including repeated mappings of "thor".
theorem survives {c : Argv.Command} {k v} (member : (k,v) ∈ c.collections) :
    (k,v) ∈ c.flagsForSelection.filterMap Argv.collection := by
  obtain ⟨raw,mem,parse⟩ := List.mem_filterMap.mp member
  have prefixFlag : raw.startsWith "-collection:" := by
    cases h : raw.startsWith "-collection:" with
    | true => rfl
    | false => simp [Argv.collection,h,guard] at parse; cases parse
  obtain ⟨rest,eq⟩ := String.startsWith_string_iff.mp prefixFlag
  have notFile : raw ≠ "-file" := by
    intro h
    rw [h] at eq
    have same := congrArg (fun s : List Char => s[1]?) eq
    change some 'c' = some 'f' at same
    contradiction
  have notBuild : raw.startsWith "-build-mode:" = false := by
    apply String.startsWith_string_eq_false_iff.mpr
    rintro ⟨suffix,h⟩
    have same := congrArg (fun s : List Char => s[1]?) (eq.trans h.symm)
    change some 'c' = some 'b' at same
    contradiction
  exact List.mem_filterMap.mpr ⟨raw,List.mem_filter.mpr ⟨mem,by simp [notFile,notBuild]⟩,parse⟩

theorem explicitLookup {s : Origins.Prepared} {k value}
    (choice : s.command.rootFor k = some value) (p : Platform) :
    (s.settings p).collections.lookup k =
      some (Origins.absolute (p.host.1 == "windows") s.cwd value) := by
  obtain ⟨left,right,eq,absent⟩ := List.lookup_eq_some_iff.mp choice
  simp only [Origins.Prepared.settings,eq,List.map_append,List.map_cons,List.append_assoc]
  apply List.lookup_eq_some_iff.mpr
  refine ⟨_,_,rfl,?_⟩
  intro pair hit
  obtain ⟨kv,member,rfl⟩ := List.mem_map.mp hit
  exact absent kv member

theorem userRoots {s : Origins.Prepared} {k value}
    (choice : s.command.rootFor k = some value) (p : Platform) (lib dir) :
    (supplied (s.settings p) lib dir).lookup k =
      some (Origins.absolute (p.host.1 == "windows") s.cwd value) := by
  refine keepsExplicit ?_ (explicitLookup choice p) _ _
  by_cases h : k = "thor"
  · subst k
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp choice
    have mem : ("thor",value) ∈ s.command.collections := by
      rw [← List.mem_reverse,eq]; simp
    exact .inr (List.any_eq_true.mpr ⟨_,survives mem,rfl⟩)
  · exact .inl h

end Production.Odin

namespace Production.Standard
open PartC ThorShipReads
set_option autoImplicit false

-- Expose the arguments to the independent tool at the exit snapshot.
-- Every user override is present in that specific invocation, with its
-- original working directory. No alternate invocation can witness the goal.
theorem withCollections {book : Book} {t : Tools} {a : Attempt} {x : Input} {opt b}
    (proof : Obligations book t)
    (fair : Schedule.Fair a.choices) (request : generation x)
    (valid : book a.platform x = some (opt,.valid b)) :
    ∃ y dst r files input lib dir,
      Native.evaluate t.processor Revision.sources a x = .done y ∧ generationOnly y ∧
      Preserved b dst y ∧ Native.ObservedFiles t.processor a x y r ∧
      Start.Complete r.visible (Start.root r.entry) files ∧
      run (Physical.effective x) (Origins.prepare a.platform (Origins.request x)) = some input ∧
      Argv.parse x.argv = some input.command ∧ opt = input.settings a.platform ∧
      a.platform.resources (.tool "thor/backend-runtime") = some (.resolved lib) ∧
      run (Surface.contents r.visible)
        (Odin.locate (Odin.directories (a.platform.host.1 == "windows") (Start.root r.entry))) =
          some dir ∧
      let roots := Odin.supplied opt lib dir
      (∀ k v, input.command.rootFor k = some v →
        roots.lookup k = some (Origins.absolute (a.platform.host.1 == "windows") x.cwd v)) ∧
      run (Surface.contents r.visible)
        (t.odin a.platform x.cwd (Odin.call (Start.root r.entry) opt roots) files) = some (some dst) := by
  obtain ⟨y,dst,done,same,directly,_⟩ := (discharge proof).valid a x opt b fair valid
  obtain ⟨only,r,files,cmd,seen,_,complete,call,_,_,ran⟩ := directly request
  obtain ⟨rules,agree,_⟩ := proof
  obtain ⟨input,prepared,parse,_,settings,cwd,_⟩ :=
    Statement.receipt (s := t.spec rules) (agree.settings _ _ _ _ valid) rfl
  rw [Tools.paths,Odin.direct] at call
  split at call
  · rename_i lib found
    simp only [ThorShipReads.chain,run,Option.bind_eq_some_iff,Option.some.injEq] at call
    obtain ⟨dir,loc,rfl⟩ := call
    refine ⟨y,dst,r,files,input,lib,dir,done,only,same,seen,complete,prepared,parse,settings,
      found,loc,?_,ran⟩
    intro k v override
    rw [settings,← cwd]
    exact Odin.userRoots override a.platform lib dir
  · contradiction

end Production.Standard

namespace Production.Odin
open PartC
set_option autoImplicit false

-- Repeated roots, an equals sign inside a path, both generated-name
-- collisions and two flags that must survive in order.
private def mixed : Options :=
  ⟨"/p","/odin","transpile",
    ["-debug","-collection:thor=first","-target:linux_arm64","-collection:thor=last=a",
     "-collection:__thor_runtime=r","-collection:__thor_project=p"],
    [("__thor_project","/p/p"),("__thor_runtime","/p/r"),("thor","/p/last=a"),("thor","/p/first")]⟩

example : call (.file "/gen/main.odin") mixed (supplied mixed "/rt" "/gen") =
    ("/odin",["check","/gen/main.odin","-file","-debug","-target:linux_arm64",
      "-collection:__thor_project_=/gen","-collection:__thor_runtime_=/rt",
      "-collection:__thor_project=/p/p","-collection:__thor_runtime=/p/r",
      "-collection:thor=/p/last=a"],[]) := by decide +kernel

example : (supplied mixed "/rt" "/gen").lookup "thor" ≠ some "/rt" := by decide +kernel
example : (supplied mixed "/rt" "/gen").lookup "thor" ≠ some "/p/first" := by decide +kernel
example : (supplied mixed "/rt" "/gen").lookup "core" = none := by decide +kernel

end Production.Odin

namespace Production.Odin
open PartC Collections
set_option autoImplicit false

private theorem freshList (keys : List String) : keys.eraseDups.Nodup := by
  match keys with
  | [] => simp
  | k :: rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups],freshList _⟩
termination_by keys.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem distinctKeys (xs : Roots) (keys : List String) (ok : keys.Nodup) :
    ((keys.filterMap (fun k => (xs.lookup k).map (k,·))).map Prod.fst).Nodup := by
  induction keys with
  | nil => simp
  | cons k rest ih =>
    obtain ⟨absent,others⟩ := List.nodup_cons.mp ok
    specialize ih others
    cases h : xs.lookup k with
    | none => simpa [h] using ih
    | some v =>
      rw [List.filterMap_cons,h,Option.map_some]
      refine List.nodup_cons.mpr ⟨?_,ih⟩
      intro mem
      obtain ⟨pair,inMap,eq⟩ := List.mem_map.mp mem
      obtain ⟨name,hit,found⟩ := List.mem_filterMap.mp inMap
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp found
      change name = k at eq
      exact absent (eq ▸ hit)

theorem noDuplicates (o : Options) (lib dir) :
    ((supplied o lib dir).map Prod.fst).Nodup := by
  apply Collections.distinct
  apply Collections.distinct
  have same : (translatedRoots o lib).map Prod.fst = (unique o.collections).map Prod.fst := by
    rw [translatedRoots,List.map_map]
    apply List.map_congr_left
    intro pair _
    simp only [Function.comp_apply]
    split
    · rename_i h
      exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1).symm
    · rfl
  change ((translatedRoots o lib).map Prod.fst).Nodup
  rw [same]
  exact distinctKeys _ _ (freshList _)

theorem sourceAndTarget {s : Origins.Prepared} {k v} {p x img}
    (choice : s.command.rootFor k = some v) (configured : Syntax.config p x s = some img)
    (lib dir : String) :
    let roots := supplied (s.settings p) lib dir
    roots.lookup k = img.collections.lookup k ∧
    roots.lookup k = some (Origins.absolute (p.host.1 == "windows") s.cwd v) ∧
    (roots.map Prod.fst).Nodup := by
  have src := (Imports.lookup configured k).1
  exact ⟨(userRoots choice p lib dir).trans ((explicitLookup choice p).symm.trans src.symm),
    userRoots choice p lib dir,noDuplicates _ _ _⟩

end Production.Odin

namespace Production.Odin
set_option autoImplicit false

private theorem divideAt {name : List Char} (clean : '=' ∉ name) (path : List Char) :
    Argv.divide '=' (name ++ '=' :: path) = some (name,path) := by
  induction name with
  | nil => simp [Argv.divide]
  | cons c rest ih =>
    have ne : c ≠ '=' := fun eq => clean (by simp [eq])
    rw [List.cons_append,Argv.divide,ite_eq_right ne,ih (fun mem => clean (List.mem_cons_of_mem _ mem))]
    rfl

-- The collection grammar permits '=' in paths. This fact alone gives
-- no permission to copy that same character into an Odin import.
theorem flagRoundTrip {k : String} (clean : '=' ∉ k.toList) (path : String) :
    Argv.collection (flag (k,path)) = some (k,path) := by
  have starts : (flag (k,path)).startsWith "-collection:" := by
    apply String.startsWith_string_iff.mpr
    exact ⟨k.toList ++ "=".toList ++ path.toList,by simp [flag]⟩
  have chars : ((flag (k,path)).drop 12).copy.toList = k.toList ++ '=' :: path.toList := by
    rw [String.toList_copy_drop]
    simp only [flag,String.toList_append,List.append_assoc]
    rfl
  unfold Argv.collection
  rw [starts]
  have unit : (guard (true = true) : Option Unit) = some () := rfl
  rw [unit]
  simp only [Option.bind_eq_bind, Option.bind_some]
  unfold Argv.split
  have copy (s : String.Slice) : s.toString = s.copy := rfl
  rw [copy,chars,divideAt clean]
  simp

example : Argv.collection "-collection:library=α dir/last=a=1" =
    some ("library","α dir/last=a=1") := by decide +kernel

end Production.Odin
