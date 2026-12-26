import P3GeneralRowProgramSites

namespace Production.Standard.General.History.Origins.Storage.Source
open PartC (Site)
open Contracts.Rows.Caller
set_option autoImplicit false

def calls : Nat → List Stmt → List Call
  | 0, _ => []
  | n+1, body => body.flatMap fun
    | .call a | .save _ _ (.call a) => [a]
    | .branch _ t l r =>
      let nested := calls n l ++ calls n r
      match t with
      | .flag _ => nested
      | .call a => a :: nested
    | _ => []

-- A caller visit is followed by the helper action, with an optional
-- reservation. Do not use the last visit to this helper in the file.
def pushAt (p src dst : Site) (i : Nat) : List Op → Bool
  | .move q a b j :: _ => decide (q = p ∧ a = src ∧ b = dst ∧ j = some i)
  | .grow q b old new :: .move q' a b' j :: _ =>
    decide (q = p ∧ b = dst ∧ old = i ∧ new = capacity i ∧ q' = p ∧
      a = src ∧ b' = dst ∧ j = some i)
  | _ => false

def visits (p src dst : Site) (i : Nat) : List Op → List Site
  | [] => []
  | .visit loc :: rest =>
    if pushAt p src dst i rest then loc::visits p src dst i rest else visits p src dst i rest
  | _ :: rest => visits p src dst i rest

def caller (body : List Stmt) (code : List Op) (n : Nat) (p src dst : Site)
    (i : Nat) : Option Call := do
  let [site] := visits p src dst i code | none
  let [a] := (calls n body).filter (fun a => a.atCall == site) | none
  return a

theorem uniqueCall {body code n p src dst i a} (ok : caller body code n p src dst i = some a) :
    a ∈ calls n body ∧ visits p src dst i code = [a.atCall] ∧
    ∀ other ∈ calls n body, other.atCall = a.atCall → other = a := by
  unfold caller at ok
  split at ok <;> try contradiction
  rename_i site chosen
  split at ok <;> try contradiction
  rename_i b one
  cases ok
  have member := List.mem_filter.mp (one.symm ▸ (List.mem_singleton_self a) :
    a ∈ (calls n body).filter (fun t => t.atCall == site))
  have loc : a.atCall = site := by simpa using member.2
  refine ⟨member.1,by rw [loc,chosen],?_⟩
  intro other inBody same
  have exactOne : other ∈ (calls n body).filter (fun t => t.atCall == site) :=
    List.mem_filter.mpr ⟨inBody,by simp [same,loc]⟩
  rwa [one,List.mem_singleton] at exactOne

end Production.Standard.General.History.Origins.Storage.Source
