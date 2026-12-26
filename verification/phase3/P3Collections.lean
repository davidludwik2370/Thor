import P3Options

/- Model the fresh support and project keys in rust/src/project.rs.
   Occupancy, including any underscores already in a user name,
   determines the answer. This bound follows from the input and is
   independent of compiler budgets. -/
namespace Production.Collections
set_option autoImplicit false
abbrev Roots := List (String × String)

def pad (s : String) : Nat → String
  | 0 => s
  | n+1 => pad s n ++ "_"

theorem width (s n) : (pad s n).length = s.length + n := by
  induction n with
  | zero => simp [pad]
  | succ n ih => simp [pad,ih,Nat.add_assoc]; rfl

def maxWidth (roots : Roots) := (roots.map (fun p => p.1.length)).foldr max 0

theorem bounded {k v roots} (hit : (k,v) ∈ roots) : String.length k ≤ maxWidth roots := by
  induction roots with
  | nil => contradiction
  | cons pair tail ih =>
    rw [maxWidth,List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp hit with rfl|mem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

def search (keys : List String) (base : String) (offset : Nat) : Nat → Nat
  | 0 => offset
  | fuel+1 =>
    if pad base offset ∈ keys then search keys base (offset+1) fuel else offset

def suffix (roots : Roots) (base : String) :=
  search (roots.map Prod.fst) base 0 (maxWidth roots+1)

def fresh (roots : Roots) (base : String) := pad base (suffix roots base)

theorem exactGap {keys base offset fuel} (gap : pad base (offset+fuel) ∉ keys) :
    pad base (search keys base offset fuel) ∉ keys ∧
    ∀ n, offset ≤ n → n < search keys base offset fuel → pad base n ∈ keys := by
  induction fuel generalizing offset with
  | zero => exact ⟨gap,by simp [search]; omega⟩
  | succ n ih =>
    rw [search]
    split
    · rename_i hit
      obtain ⟨free,earlier⟩ := ih (offset := offset+1) (by rw [show offset+1+n = offset+(n+1) by omega]; exact gap)
      refine ⟨free,fun k lo hi => ?_⟩
      by_cases first : k = offset
      · rwa [first]
      · exact earlier k (by omega) hi
    · exact ⟨by assumption,by omega⟩

theorem firstFree (roots base) :
    fresh roots base ∉ roots.map Prod.fst ∧
    ∀ n, n < suffix roots base → pad base n ∈ roots.map Prod.fst := by
  have gap : pad base (0 + (maxWidth roots + 1)) ∉ roots.map Prod.fst := by
    intro hit
    obtain ⟨⟨key,val⟩,member,eq⟩ := List.mem_map.mp hit
    change key = _ at eq
    subst key
    have impossible := bounded member
    rw [width] at impossible
    omega
  have ok := exactGap gap
  exact ⟨ok.1,fun n => ok.2 n (Nat.zero_le n)⟩

def install (roots : Roots) (base path : String) : Roots :=
  (fresh roots base,path)::roots

theorem keepsUser {roots : Roots} {name value} (member : (name,value) ∈ roots)
    (base path) : (install roots base path).lookup name = roots.lookup name := by
  have ne : name ≠ fresh roots base := fun eq =>
    (firstFree roots base).1 (eq ▸ List.mem_map_of_mem (f := Prod.fst) member)
  have h : (name == fresh roots base) = false := by simp [ne]
  simp [install,List.lookup,h]
theorem distinct (roots base path) (unique : (roots.map Prod.fst).Nodup) :
    ((install roots base path).map Prod.fst).Nodup :=
  List.nodup_cons.mpr ⟨(firstFree roots base).1,unique⟩

def runtime := "__thor_runtime"
def project := "__thor_project"
def standard (roots : Roots) (lib dir : String) :=
  install (install roots runtime lib) project dir

theorem compatible {roots name value} (member : (name,value) ∈ roots)
    (lib dir) : (standard roots lib dir).lookup name = roots.lookup name := by
  exact (keepsUser (roots := install roots runtime lib)
    (List.mem_cons_of_mem _ member) project dir).trans (keepsUser member runtime lib)

theorem installed (roots lib dir) :
    (standard roots lib dir).lookup (fresh roots runtime) = some lib ∧
    (standard roots lib dir).lookup (fresh (install roots runtime lib) project) = some dir := by
  constructor
  · unfold standard
    rw [keepsUser (roots := install roots runtime lib)
      (value := lib) List.mem_cons_self project dir]
    exact List.lookup_cons_self
  · exact List.lookup_cons_self

private def taken : Roots :=
  [(runtime,"r"),(runtime ++ "_","r1"),(project,"p"),(project ++ "__","p2")]
example : fresh taken runtime = "__thor_runtime__" := by decide +kernel
example : fresh taken project = "__thor_project_" := by decide +kernel
example : (standard taken "lib" "dir").lookup runtime = some "r" := by decide +kernel

end Production.Collections
