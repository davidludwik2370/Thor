import P3RichProofs

/- The consumer of a borrowed result is not necessarily its immediate
   caller. This is a statement about the same code generator used by
   monomorphic applications. No bound on the number of calls is needed. -/
namespace Production.Standard.Interpolation
open PartC Calls
set_option autoImplicit false

abbrev Link := Site × String

def via (e : Expr) : List Link → Expr
  | [] => e
  | (p,k)::rest => propose p false (some (.info .text))
      (callCode [via e rest] (.call p k 1))

def inOrder (links : List Link) := links.reverse.map fun (p,k) => Step.call p k 1

theorem composed {e : Expr} {p n}
    (endAt : e.code.getLast? = some (.format (.finish p n false))) (links : List Link) :
    (via e links).borrow =
      (e.code ++ [.bind p p,.read p p] ++ inOrder links,[.free p p false]) := by
  induction links with
  | nil => simp [via,Expr.borrow,endAt,inOrder]
  | cons link rest ih =>
    obtain ⟨q,k⟩ := link
    have program : (via e ((q,k)::rest)).code =
        (e.code ++ [.bind p p,.read p p] ++ inOrder rest) ++ [.call q k 1,.free p p false] := by
      simp [via,propose,Ty.plain,callCode,ih]
    have last : (via e ((q,k)::rest)).code.getLast? = some (.free p p false) := by
      rw [program,List.getLast?_append]
      rfl
    simp only [Expr.borrow,last]
    simp [program,keepAlive,cleanupStep,inOrder,List.takeWhile]

theorem enclosing {e : Expr} {p n}
    (endAt : e.code.getLast? = some (.format (.finish p n false)))
    (links : List Link) (consumer : List Step) :
    (via e links).consume consumer =
      e.code ++ [.bind p p,.read p p] ++ inOrder links ++ consumer ++ [.free p p false] := by
  simp [Expr.consume,composed endAt]

-- The resolver may bind a name from another package. The call must
-- record the selected symbol, even if its local spelling differs.
inductive Linked (c : Check) (first : Expr) : List Link → Expr → Prop where
  | start : Linked c first [] first
  | next {links input result name p f}
      (inner : Linked c first links input)
      (selected : c.globals.lookup name = some f)
      (mono : f.poly = false)
      (text : f.result = some (.info .text))
      (checked : application c name p [input] = some result) :
      Linked c first ((p,f.symbol)::links) result

theorem selectedCode {c e links result} (valid : Linked c e links result) :
    result = via e links := by
  induction valid with
  | start => rfl
  | @next links input result name p f _ hit mono text checked ih =>
    simp [application,hit,mono,text,guard,Option.bind_eq_some_iff] at checked
    obtain ⟨_,_,rfl⟩ := checked
    subst input
    rfl

theorem ordinary {c e links result p n}
    (valid : Linked c e links result)
    (endAt : e.code.getLast? = some (.format (.finish p n false)))
    (consumer : List Step) :
    result.consume consumer =
      e.code ++ [.bind p p,.read p p] ++ inOrder links ++ consumer ++ [.free p p false] := by
  rw [selectedCode valid]
  exact enclosing endAt links consumer

end Production.Standard.Interpolation
