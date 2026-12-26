import ThorFrontUses
import ThorFrontBytes

namespace ThorFrontReplay
open ThorInput ThorFrontUses

-- A row identifies an actual use, its binding (both byte offsets) and its
-- contextual type. Repeated uses have separate rows even for one declaration.
structure Row where
  site : Nat
  binder : Nat
  ty : Ty
  deriving DecidableEq, Repr

def atToken (ts : Tokens) (env : Env) (site : Nat) (need : Need) : Option Row := do
  let tok ← ts.find? (·.pos == site)
  let x ← resolve tok.text env
  if tok.text != [59] && x.id == need.2 && x.ty == need.1 then
    return ⟨site,x.position,x.ty⟩
  else none

def Refers (ts : Tokens) (env : Env) (site : Nat) (need : Need) (row : Row) : Prop :=
  ∃ tok ∈ ts, tok.text ≠ [59] ∧ tok.pos = site ∧ ∃ x ∈ env, x.name = tok.text ∧
    resolve tok.text env = some x ∧ x.id = need.2 ∧ x.ty = need.1 ∧
    row = ⟨site,x.position,x.ty⟩

theorem nearest {ts env site need row} (h : atToken ts env site need = some row) :
    Refers ts env site need row := by
  simp only [atToken,bind,Option.bind_eq_some_iff] at h
  obtain ⟨tok,ht,x,hx,ok⟩ := h
  split at ok
  · rename_i found
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at found
    cases ok
    exact ⟨tok,List.mem_of_find?_eq_some ht,found.1.1,by simpa using List.find?_some ht,x,
      (declared hx).1,(declared hx).2,hx,found.1.2,found.2,rfl⟩
  · contradiction

-- Bridge the token-domain link back to the original source buffer.
theorem original {raw ts env site need row}
    (scanned : scan raw 0 [] [] = some ts) (h : Refers ts env site need row) :
    ∃ pre post : Bytes, ∃ x ∈ env, raw = pre ++ x.name ++ post ∧ site = pre.length ∧
      resolve x.name env = some x ∧ x.id = need.2 ∧ row = ⟨site,x.position,need.1⟩ := by
  obtain ⟨tok,ht,nonsemi,rfl,x,hx,name,hr,hi,ty,rfl⟩ := h
  obtain ⟨pre,post,bytes,pos⟩ := ThorFrontBytes.source scanned ht nonsemi
  exact ⟨pre,post,x,hx,by rw [name,bytes],pos,by rw [name,hr],hi,by rw [ty]⟩

-- Require exact alignment. An omitted operand cannot be hidden by zip
-- truncation or by deduplicating uses with the same spelling.
def read (ts : Tokens) (env : Env) :
    List (Option Need) → List Nat → Option (List Row)
  | [], [] => some []
  | none::ns, _::ps => read ts env ns ps
  | some n::ns, p::ps => do
    let r ← atToken ts env p n
    return r :: (← read ts env ns ps)
  | _, _ => none

inductive Matches (ts : Tokens) (env : Env) :
    List (Option Need) → List Nat → List Row → Prop where
  | nil : Matches ts env [] [] []
  | skip {p ns ps rs} : Matches ts env ns ps rs → Matches ts env (none::ns) (p::ps) rs
  | cons {n p ns ps r rs} : Refers ts env p n r → Matches ts env ns ps rs →
      Matches ts env (some n::ns) (p::ps) (r::rs)

theorem complete {ts env ns ps rows} (h : read ts env ns ps = some rows) :
    Matches ts env ns ps rows := by
  induction ns generalizing ps rows with
  | nil =>
    cases ps with
    | nil => cases h; exact .nil
    | cons => contradiction
  | cons n ns ih =>
    cases ps with
    | nil => cases n <;> contradiction
    | cons p ps =>
      cases n with
      | none => exact .skip (ih h)
      | some n =>
        simp only [read,bind,Option.bind_eq_some_iff] at h
        obtain ⟨r,hr,rs,hs,ok⟩ := h
        cases ok
        exact .cons (nearest hr) (ih hs)

def event (ts : Tokens) (e : Event) : Option (List Row) :=
  let exprs := (operands e.op).flatMap needs
  match e.op with
  | .init .. | .result .. => read ts e.locals exprs e.positions.tail
  | .assign .. | .early .. => read ts e.locals exprs e.positions
  | .copySlice _ _ i => read ts e.locals [some (.slice,i)] e.positions.tail
  | .storeHeader i j => read ts e.locals [some (.cell,i),some (.slice,j)] e.positions
  | .sectionOf _ _ i lo hi => do
    -- The current parser records the base but not positions for slice bounds.
    guard (lo.all immediate && hi.all immediate)
    read ts e.locals [some (.slice,i)] e.positions.tail
  | .param .. | .constantSlice .. | .enter | .leave => some []

def check (src : Bytes) : Option (List Row) := do
  let ts ← scan src 0 [] []
  let ps ← derive false src
  let parts ← (ps.flatMap Procedure.events).mapM (event ts)
  return parts.flatten

def accepts (src : Bytes) (rows : List Row) := decide (check src = some rows)

theorem exactRows {src rows} (h : accepts src rows = true) :
    ∃ ts ps parts, scan src 0 [] [] = some ts ∧ derive false src = some ps ∧
      (ps.flatMap Procedure.events).mapM (event ts) = some parts ∧ rows = parts.flatten := by
  simp only [accepts,decide_eq_true_eq,check,bind,Option.bind_eq_some_iff] at h
  obtain ⟨ts,ht,ps,hp,parts,he,eq⟩ := h
  cases eq
  exact ⟨ts,ps,parts,ht,hp,he,rfl⟩

theorem different {src rows other} (h : accepts src rows = true) (diff : other ≠ rows) :
    accepts src other = false := by
  simp [accepts] at *
  exact fun h' => diff (Option.some.inj (h'.symm.trans h))

end ThorFrontReplay
