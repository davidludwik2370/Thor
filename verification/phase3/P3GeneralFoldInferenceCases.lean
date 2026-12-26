import P3GeneralFoldRanks
import P3GeneralFoldTypeCases

namespace Production.Standard.General.Source.Sequence.Fold.Inference.Tests
open PartC (Value)
open Application Control.Cases
set_option autoImplicit false
set_option maxRecDepth 6000

def idType := Ground.declared (site 1,[])
def other := Ground.declared (site 2,[])
def arrow (t : Ground) := Ground.callable false "odin" [⟨idType,.inferred,none,false⟩] [t]
def decl (v : Value) : Declaration :=
  { original := ⟨(site 6,[("$T",v)]),false,"odin",[
      ⟨"f",site 7,⟨arrow idType,.inferred,none,false⟩⟩,
      ⟨"x",site 8,⟨idType,.inferred,none,false⟩⟩],[⟨idType,none⟩]⟩ }
def binder : Pattern := ⟨"T",⟨0,[.argument 0]⟩,false,
  [.input ⟨0,[.result 0]⟩,.input ⟨1,[]⟩,.output 0 []]⟩
def scheme : Scheme := { implicitTypes := [binder], defaults := [] }
def call : Invocation :=
  ⟨"twice",[⟨some "x","Id(7)",[none]⟩,⟨some "f","step",[none]⟩]⟩

theorem reordered (tags : TypeTokens) (layouts : Layouts) :
    Binds tags layouts (decl (tags.token idType)) scheme
      [[.typed idType],[.typed (arrow idType)]] call [[("T",idType)]] := by
  refine ⟨by simp [decl,scheme,binder],by simp [scheme],by simp [scheme],?_,
    [⟨[1],1,⟨some "x","Id(7)",[none]⟩⟩,⟨[0],0,⟨some "f","step",[none]⟩⟩],
    [(1,.typed idType),(0,.typed (arrow idType))],rfl,rfl,?_⟩
  · intro k h _
    have e : k = "$T" := List.mem_singleton.mp h
    exact ⟨"T",List.mem_singleton_self _,e⟩
  · intro b mem
    have e : b = binder := List.mem_singleton.mp mem
    subst b
    refine ⟨idType,rfl,rfl,rfl,rfl,?_,?_⟩
    · intro u h
      simp [binder] at h
      rcases h with rfl | rfl | rfl <;> rfl
    · intro path h
      simp [binder] at h
      subst path
      rfl

theorem distinctResult (tags : TypeTokens) (layouts : Layouts) :
    ¬Matches tags layouts (decl (tags.token idType)) scheme
      [(0,.typed (arrow other))] [[("T",idType)]] binder := by
  intro h
  have eq := repeatWithin h (path := [.result 0]) (by simp [binder])
  change some other = some idType at eq
  simp [other,idType,site] at eq

theorem projections (layouts : Layouts) :
    let t := Ground.slice (.map (.fixed 4 idType) other)
    projectType layouts [.slice,.domain,.array] t = some idType ∧
    projectType layouts [.slice,.range] t = some other ∧
    projectType layouts [.slice,.range,.array] t = none ∧
    projectType layouts [.argument 1] (arrow idType) = none :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem contextual (layouts : Layouts) (v : Value) :
    let d := { decl v with defaults := [(site 8,v)] }
    let s := { scheme with defaults := [(site 8,idType)] }
    derive layouts d s [] ⟨1,[]⟩ = some idType ∧
    derive layouts d s [(1,.contextual)] ⟨1,[]⟩ = none ∧
    derive layouts d s [(1,.constant other)] ⟨1,[]⟩ = some other :=
  ⟨rfl,rfl,rfl⟩

open Ranking
theorem scores :
    Ranking.total 0 [.actual 0] 0 0 = 301 ∧
    Ranking.total 0 [.actual 0,.fallback 0] 0 0 = 300 ∧
    Ranking.total 0 [.variadic [0]] 0 0 = 300 ∧
    Ranking.total 0 [.emptyRest] 0 0 = -602 ∧
    Ranking.total 0 [.actual 1] 0 0 > Ranking.total 0 [.actual 2] 0 0 ∧
    Ranking.total 0 [.actual 1,.actual 2] 0 0 = Ranking.total 0 [.actual 2,.actual 1] 0 0 ∧
    Ranking.total 2 [.actual 0] 2 0 > Ranking.total 2 [.actual 0] 1 0 ∧
    prefer false false false > prefer true false true ∧
    prefer true false true > prefer true false false := by decide

theorem penalties :
    ¬Grade.fits (some (.typed idType)) idType false .fixed (.actual 1) ∧
    ¬Grade.fits (some (.typed idType)) idType false .fixed (.fallback 0) ∧
    ¬Grade.fits none idType false .fixed (.actual 0) := by
  simp [Grade.fits]

end Production.Standard.General.Source.Sequence.Fold.Inference.Tests

