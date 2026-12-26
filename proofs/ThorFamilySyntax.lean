import ThorFamilyParse

/- Comment attachment is part of parsing. Exclude invisible insertions
   anywhere in a comment-free tree before assigning preorder indices. -/
namespace ThorFamilySyntax
open ThorFrontParse
open ThorFamilyParse (raw declarations)
open ThorFamilyWords (token)
open ThorFamilyLex (enc whole integer Whole)
open ThorScalar (admissible text well)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- Both slash comments and hash-bang lines can contribute a file node.
def Clear (xs : List Nat) := ∀ k : Nat, k = 47 ∨ k = 35 → k ∉ xs

theorem noComment {xs : List Nat} (h : Clear xs) : commentTail xs = none := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have ne : x ≠ 47 := fun e => h _ (.inl rfl) (e ▸ List.mem_cons_self)
    have hash : x ≠ 35 := fun e => h _ (.inr rfl) (e ▸ List.mem_cons_self)
    simp [commentTail,ne,hash]

theorem groupEmpty (n hi) {xs} (h : Clear xs) (trailing canStart) :
    docGroup trailing hi n xs canStart none = none := by
  induction n generalizing xs trailing canStart with
  | zero => rfl
  | succ n ih =>
    have free : Clear (xs.dropWhile horizontal) :=
      fun k hk m => h k hk ((List.dropWhile_sublist _).subset m)
    have a : Clear ((xs.dropWhile horizontal).tail) :=
      fun k hk m => free k hk ((List.tail_sublist _).subset m)
    have b : Clear ((xs.dropWhile horizontal).dropWhile (· != 10)) :=
      fun k hk m => free k hk ((List.dropWhile_sublist _).subset m)
    cases trailing <;> cases canStart <;>
      simp [docGroup,noComment free,ih a,ih b]

theorem docsEmpty {xs} (h : Clear xs) (lo hi trailing) :
    docsAt xs lo hi trailing = [] := by
  have free : Clear ((xs.drop lo).take (hi-lo)) :=
    fun k hk m => h k hk ((List.drop_sublist _ _).subset ((List.take_sublist _ _).subset m))
  simp [docsAt,groupEmpty _ _ free]

mutual
theorem sameTree {xs} (h : Clear xs) (t : Tree) (lo hi) : withDocs xs lo hi t = t := by
  cases t with
  | node r cs fs ds =>
    simp only [withDocs,docsEmpty h,ite_self,List.nil_append,List.append_nil,
      sameForest h cs]

theorem sameForest {xs} (h : Clear xs) (ts : List Tree) (lo hi) :
    documented xs lo hi ts = ts := by
  cases ts with
  | nil => rfl
  | cons t ts => simp only [documented,sameTree h t,sameForest h ts]
end

theorem clean {s k} (key : k = 47 ∨ k = 35) (h : Whole s) : k ∉ enc s := by
  intro m
  obtain ⟨b,m,e⟩ := List.mem_map.mp m
  have yes := (ThorFamilyLex.atomPart (List.all_eq_true.mp h.1 b m)).1
  rw [e] at yes
  rcases key with rfl|rfl <;> contradiction

theorem lines {x used xs k} (key : k = 47 ∨ k = 35) (arg : ThorScalar.name x) (legal : well used xs) (lib) :
    k ∉ enc (ThorScalar.rows .thor lib x xs) := by
  induction xs generalizing x used with
  | nil =>
    simp only [ThorScalar.rows,ThorFamilyLex.joined]
    apply List.not_mem_append (List.not_mem_append (by (rcases key with rfl|rfl <;> decide)) (clean key (whole arg)))
    cases lib <;> (rcases key with rfl|rfl <;> decide)
  | cons s ss ih =>
    simp only [well,Bool.and_eq_true_iff] at legal
    obtain ⟨⟨⟨⟨id, _⟩,num⟩,op⟩,more⟩ := legal
    have sym : k ∉ enc [32,s.op,32] := by
      simp [ThorScalar.supported] at op
      rcases op with (h|h)|h <;> rw [h] <;> (rcases key with rfl|rfl <;> decide)
    simp only [ThorScalar.rows,ThorFamilyLex.joined]
    refine List.not_mem_append ?_ (ih id more)
    refine List.not_mem_append (List.not_mem_append ?_ (clean key (whole arg))) (by (rcases key with rfl|rfl <;> decide))
    refine List.not_mem_append (List.not_mem_append ?_ (clean key (integer num))) sym
    exact List.not_mem_append (List.not_mem_append (by (rcases key with rfl|rfl <;> decide)) (clean key (whole id))) (by (rcases key with rfl|rfl <;> decide))

theorem free {lib f} (ok : admissible lib f) : Clear (raw lib f) := by
  intro k key
  simp only [admissible,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨pk,sym⟩,arg⟩,_⟩,_⟩,more⟩ := ok
  have pkg : k ∉ enc f.pkg := by
    cases lib
    · change (f.pkg == ThorScalar.ascii "main") = true at pk
      rw [beq_iff_eq.mp pk]; (rcases key with rfl|rfl <;> decide)
    · exact clean key (whole pk)
  simp only [raw,text,ThorFamilyLex.joined]
  refine List.not_mem_append (List.not_mem_append ?_ (by (rcases key with rfl|rfl <;> decide))) (lines key arg more lib)
  refine List.not_mem_append (List.not_mem_append ?_ (by (rcases key with rfl|rfl <;> decide))) (clean key (whole arg))
  refine List.not_mem_append (List.not_mem_append ?_ ?_) (clean key (whole sym))
  · exact List.not_mem_append (by (rcases key with rfl|rfl <;> decide)) pkg
  · cases lib <;> (rcases key with rfl|rfl <;> decide)

def root (lib) (f : ThorScalar.File) :=
  build "File" (0,(raw lib f).length) ((declarations lib f).map Item.tree)
    [("package",extent (token f.pkg 8))] [] "" (txt (token f.pkg 8))

theorem exactTree {lib f} (ok : admissible lib f) :
    ThorFamilyParse.tree lib f = root lib f := by
  simp [ThorFamilyParse.tree,root,fileTree,docsEmpty (free ok),sameForest (free ok)]

def packet (lib f) := exportTree (raw lib f) (root lib f)

theorem parsed {lib f} (ok : admissible lib f) :
    derive (raw lib f) = some (packet lib f) := by
  rw [ThorFamilyParse.parsed ok,ThorFamilyParse.packet,exactTree ok]
  rfl

end ThorFamilySyntax
