import P3GeneralSourceWhen
import P3GeneralHostScalar

namespace Production.Standard.General.Source.Raw
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold Resolved.Core
set_option autoImplicit false

def Types.receivesCallback (head : Linking.Head Ground) :=
  head.inputs.any fun p => match p.param.type with
    | .callable .. => true
    | _ => false

namespace Direct

def select (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (t : Tree) (widths : List Nat) : Option Direct := do
  guard ((header t).kind == "Call")
  let f ← child t "callee"
  let name ← resolve s a (← useAt u f bs)
  let (head,fills) ← Types.describe s a name.site
  guard (!Types.receivesCallback head)
  route u t f widths head fills

def atPath (s : Universe) (sel : Selection) (file : String) (indices widths : List Nat) := do
    let (u,t) ← Reference.Surface.Opened.unique s.files (fun f => path f.1 == file)
    let (x,bs) ← descend u sel t [] indices
    select s sel.global u bs x widths

theorem origin {s a u bs t ns call} (ok : select s a u bs t ns = some call) :
    call.atCall = site u t ∧ ∃ f use d,
      child t "callee" = some f ∧ call.atName = nameSite u f ∧ useAt u f bs = some use ∧
      resolve s a use = some d ∧ Types.signature s a d.site = some call.head ∧
      call.head.key = (d.site,[]) := by
  simp only [select,route,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,f,chosen,use,atUse,d,found,⟨h,defaults⟩,read,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  have sig : Types.signature s a d.site = some h := by rw [Types.signature,read]; rfl
  exact ⟨rfl,f,use,d,chosen,rfl,atUse,found,sig,(Types.sourceHead sig).1⟩

def output (c : Direct) : Wiring.Pack :=
  c.head.signature.results.map (fun t => (t,.value))

def slots (c : Direct) := c.written.map Prod.snd

end Direct
end Production.Standard.General.Source.Raw
