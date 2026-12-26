import P3GeneralSurface

namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

-- Each nested instance has two independent components. Its own
-- substitution can be recovered without knowing the enclosing program.
theorem unanchor {h : Header} {k : Callee} (same : k.1 = h.head.key.1) :
    localKey h (anchored h k) = some k := by
  rcases k with ⟨site,args⟩
  simp only at same
  subst site
  unfold localKey anchored
  split <;> simp [guard]

theorem localUnique {h : Header} {k j : Callee}
    (a : k.1 = h.head.key.1) (b : j.1 = h.head.key.1)
    (same : anchored h k = anchored h j) : k = j :=
  Option.some.inj ((unanchor a).symm.trans
    ((congrArg (localKey h) same).trans (unanchor b)))

-- Each descent must preserve all outer parameters, including hidden
-- type and permission tags. This holds through arbitrary nesting.
theorem sameEnclosure {a b : Callee} (ok : enclosing a = enclosing b) :
    a.2 = b.2 := by
  rcases a with ⟨_,xs⟩
  rcases b with ⟨_,ys⟩
  simp only [enclosing] at ok ⊢
  induction xs generalizing ys with
  | nil => simpa using ok.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at ok
    | cons y ys =>
      obtain ⟨l,r⟩ := List.cons.inj ok
      have head : x = y := by
        apply Prod.ext
        · exact (String.append_right_inj "#up.").mp (congrArg Prod.fst l)
        · have snd := congrArg Prod.snd l
          exact snd
      rw [head,ih ys r]

namespace Lexical

theorem lookupIdentity {net : Network} {key e} (found : lookup net key = some e) :
    e.template.head.key.1 = key.1 ∧
    e.template.head.key.2 = key.2.filter (fun row => row.1.startsWith "#up.") := by
  have ok := List.find?_some found
  simpa [Header.matchesContext] using ok

-- Source elaboration and independent return checking must inspect
-- the same declaration. A second instance may have the same source
-- span but a different layout, so a site-only lookup is insufficient.
theorem selection {net : Network} {key e} (ok : lookup net key = some e) :
    (catalogue net).find? (fun row => row.2.matchesContext key) =
      some (e.template.symbol,e.template) := by
  rw [catalogue,List.find?_map]
  change (lookup net key).map _ = _
  rw [ok]
  rfl

theorem layout {net : Network} {d : Decl} {e}
    (ok : lookup net d.head.key = some e) :
    RecordDelivery.catalogueAt (catalogue net) d = some e.template.catalogue := by
  rw [RecordDelivery.catalogueAt,selection ok]
  rfl

theorem signatureSelection {net : Network} {key e h}
    (ok : lookup net key = some e) (typed : resolveInstance e.template key = some h) :
    signatureAt (catalogue net) key = some (h.instantiated key).signature := by
  simp [signatureAt,selection ok,typed]

theorem noCrossing {a b : Callee} {left right : Network} {e f k}
    (l : lookup left k = some e) (r : lookup right k = some f)
    (x : e.template.head.key.2 = enclosing a)
    (y : f.template.head.key.2 = enclosing b) :
    a.2 = b.2 := by
  apply sameEnclosure
  rw [← x,← y,(lookupIdentity l).2,(lookupIdentity r).2]

-- Siblings and children see exactly the statically established
-- environment. The caller contributes neither values nor declarations.
theorem snapshot {s rows hs g e}
    (built : finish s rows hs = some g) (inside : e ∈ g.children) :
    e.visible = g.scope.headers ∧ e.captured = g.scope.consts ∧
      ∀ x ∈ e.captured, staticOperand x.2 = true := by
  simp [finish,Option.bind_eq_some_iff,guard,failure] at built
  obtain ⟨ok,rfl⟩ := built
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp inside
  exact ⟨rfl,rfl,fun x member => ok x.1 x.2 member⟩

theorem siblingScope {add s rows g e}
    (built : openGroup add s rows = some g) (inside : e ∈ g.children) :
    e.visible = g.scope.headers ∧ e.captured = g.scope.consts ∧
      ∀ x ∈ e.captured, staticOperand x.2 = true := by
  unfold openGroup at built
  split at built
  · cases built
    simp at inside
  · cases hp : rows.partition procedure with
    | mk f rest =>
      cases hd : rest.partition fixed with
      | mk decls actions =>
        cases hv : decls.partition (fun r => r[3]?.any (·.text == "struct")) with
        | mk shapes values =>
          simp only [hp,hd,hv] at built
          obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp built
          obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
          obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
          obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
          obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
          exact snapshot eq inside

-- A captured expression tree can construct a value out of closed
-- literals. It cannot contain a caller-name lookup, a read, a call or
-- a store at any depth. A callback literal identifies a body by key.
inductive ClosedTree : Expr → Prop where
  | atom (v : Item) : ClosedTree (.literal v)
  | relabel (p : Site) (a b : Abi) (e : Expr) (h : ClosedTree e) :
      ClosedTree (.primitive p (.scalar (.relabel a b)) [e])
  | packed (p : Site) (t : Abi) (e : Expr) (h : ClosedTree e) :
      ClosedTree (.primitive p (.packField t) [e])
  | init (p : Site) (t : Abi) : ClosedTree (.primitive p (.initialize t) [])
  | array (p : Site) (n : Nat) (t : Abi) (xs : List Expr)
      (all : ∀ x ∈ xs, ClosedTree x) : ClosedTree (.primitive p (.construct n t) xs)
  | join (p : Site) (xs : List Expr) (all : ∀ x ∈ xs, ClosedTree x) :
      ClosedTree (.primitive p .concatenate xs)

theorem constantClosed (e : Expr) : constant e = true → ClosedTree e := by
  induction e using constant.induct
    (motive_2 := fun xs => Surface.constants xs = true → ∀ x ∈ xs, ClosedTree x)
  case case1 => exact fun _ => .atom _
  case case2 ih => exact fun h => .relabel _ _ _ _ (ih (by simpa [constant] using h))
  case case3 ih => exact fun h => .packed _ _ _ (ih (by simpa [constant] using h))
  case case4 ih => exact fun h => .array _ _ _ _ (ih (by simpa [constant] using h))
  case case5 ih => exact fun h => .join _ _ (ih (by simpa [constant] using h))
  case case6 => exact fun _ => .init _ _
  case case7 t a b c d e f =>
    rw [constant.eq_7 _ a b c d e f]
    simp
  case case8 mem => cases mem
  case case9 x xs head tail h y mem =>
    rw [Surface.constants,Bool.and_eq_true] at h
    rcases List.mem_cons.mp mem with rfl | inside
    · exact head h.1
    · exact tail h.2 y inside

theorem captureClosed {add s rows g e name value}
    (built : openGroup add s rows = some g) (inside : e ∈ g.children)
    (bound : (name,Operand.term value) ∈ e.captured) : ClosedTree value :=
  constantClosed value ((siblingScope built inside).2.2 _ bound)

theorem parameterShadows {h : Header} {xs : Static} {f}
    (arg : f ∈ h.head.inputs) (x : Operand) :
    (f.name,x) ∉ inherited h xs := by
  intro hit
  have test := (List.mem_filter.mp hit).2
  have included := List.mem_map_of_mem (f := Linking.Formal.name) arg
  simp [included] at test

end Lexical

theorem truncatesTowardZero {q : Rat} {w}
    (ok : truncateWord q = some w) :
    w.toInt = q.num.tdiv q.den := by
  simp [truncateWord,Option.bind_eq_some_iff,guard,failure] at ok
  obtain ⟨⟨lo,hi⟩,rfl⟩ := ok
  exact BitVec.toInt_ofInt_eq_self (by decide) lo hi

end Production.Standard.General.Reference.Surface
