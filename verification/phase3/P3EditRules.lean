import P3Corrections
import P3Attributes

/- Check recommendations on the *original* declaration, before any
   earlier insertion or deletion in the batch has moved its name.
   Only its own header and terminator belong to a declaration here.
   A nested local is checked afresh against its own attributes. -/
namespace Production.Corrections
open PartC Standard.Calls Standard.Attributes
open ThorInput (Bytes word)
set_option autoImplicit false

structure Protected where
  start : Nat
  name : Nat
  header : List Nat
  terminal : Option Nat
  policy : Policy

def Protected.permitsEdit (z : Protected) (b : Bytes) (e : Change) : Bool :=
  if e.lo == e.hi then
    !(z.start ≤ e.lo && e.lo ≤ z.name && z.policy.muted .unused)
  else if b[e.lo]? == some 59 && e.hi == e.lo+1 then
    !(z.terminal == some e.lo && z.policy.muted .semicolon)
  else if z.header.contains e.lo && e.text == word ">" then !z.policy.muted .immutable
  else if z.header.contains e.lo && e.text == word "fn" then !z.policy.muted .pure
  else !(e.lo ≤ z.name && z.name < e.hi && z.policy.muted .unused)

-- Foreign and native annotations may be stacked or mixed with Thor
-- annotations. They neither inherit nor erase a Thor suppression.
def metadata (atSign form : Node) (a : Parsed) : Parsed :=
  let members := if form.text == "(" then items form else [[form]]
  members.foldl (fun saved xs =>
    if xs.head?.any (fun n => ["unused","vet_ignore"].contains n.text) then
      (add atSign form saved xs).getD saved
    else saved) a

def protectedAt (b : Bytes) (start : Nat) (pol : Parsed) : List Node → Option Protected
  | atSign::v::xs => do
    if atSign.text == "@" then
      return ← protectedAt b start (metadata atSign v pol) xs
    if atSign.text == ";" then
      guard (b[atSign.site.2.1]? != some 59)
      return ← protectedAt b start pol (v::xs)
    let row := (v::xs).takeWhile (·.text != ";")
    let last := ((v::xs).drop row.length).head?.map (·.site.2.1)
    return ⟨start,atSign.site.2.1,row.map (·.site.2.1),last,pol.policy⟩
  | _ => none

mutual
  def protections (b : Bytes) : List Node → List Protected
    | [] => []
    | x::xs =>
      let here := if x.text == "@" then (protectedAt b x.site.2.1 {} (x::xs)).toList else []
      here ++ nested b x ++ protections b xs
  def nested (b : Bytes) : Node → List Protected
    | .mk _ _ body => protections b body
end

def zones (b : Bytes) (ts : ThorInput.Tokens) : Option (List Protected) := do
  if !ts.any (·.text == [64]) then return []
  let ([],rev) ← (ThorFrontParse.join ts).foldlM (group "" b) ([],[]) | none
  return protections b rev.reverse

def authorized (b : Bytes) (ts : ThorInput.Tokens) (changes : List Change) : Bool :=
  (zones b ts).any fun protectedSites =>
    changes.all fun e => protectedSites.all (·.permitsEdit b e)

theorem eachChange {b ts changes ps e z}
    (allowed : authorized b ts changes) (parsed : zones b ts = some ps)
    (changed : e ∈ changes) (bound : z ∈ ps) : Protected.permitsEdit z b e = true := by
  simp only [authorized,parsed,Option.any_some,List.all_eq_true] at allowed
  exact allowed e changed z bound

end Production.Corrections
