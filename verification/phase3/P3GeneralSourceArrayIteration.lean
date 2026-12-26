import P3GeneralSourceIntervals

namespace Production.Standard.General.Source.Raw.Body.ArrayIteration
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold Resolved.Core Control Equations
set_option autoImplicit false

structure Domain where
  p : Site
  n : Nat
  elem : Ground
  rep : ScalarRep
  ref : Bool
  elementName : Bool
  indexName : Bool

def fits (rep : ScalarRep) (n : Nat) :=
  Scalars.integralType rep && (n == 0 || (Scalars.number rep (n-1 : Nat) false).isSome)

theorem last {r n} (ok : fits r (n+1)) : ∃ i, Scalars.number r n false = some i := by
  simpa [fits,Option.isSome_iff_exists] using (Bool.and_eq_true_iff.mp ok).2

-- Capture the domain once. A reference to a named array stays live
-- throughout the loop. For a value binder load only the current row
-- when entering its iteration, after all preceding writes and defers.
def visit (d : Domain) (base : Item) (i : Nat) (k : List Item → Term Item) : Term Item :=
  match Scalars.number d.rep i false with
  | none => trap d.p "Typed loop index is out of range"
  | some current =>
  let index := if d.indexName then [current] else []
  if d.elementName then
    let role := if d.ref then Wiring.Role.place true true else .value
    let load := match d.elem with
      | .aggregate "soa.row" row => Slot.loadRow d.p row base i
      | _ => Slot.fetch d.p d.elem role base i
    .bind load fun v =>
      match d.elem,d.ref,Slot.inlineType d.elem with
      | .fixed ..,false,some shape => locked [(d.p,shape)] v fun xs => k (xs ++ index)
      | _,_,_ => k (v ++ index)
  else k index

theorem beforeVisit {d : Domain} {i : Nat} (bad : Scalars.number d.rep i false = none) (base k) :
    visit d base i k = trap d.p "Typed loop index is out of range" := by
  simp [visit,bad]

def run (d : Domain) (source : Term Item) (k : List Item → Nat → Term Item) : Term Item :=
  .bind source fun
    | [base] =>
      let upper := values [.data (.number (BitVec.ofNat 64 d.n))]
      Interval.run d.p .integer false (.data (.number 1)) (values [.data (.number 0)]) upper fun
        | .data (.number index),serial => visit d base index.toNat fun xs => k xs serial
        | _,_ => Resolved.malformed "array cursor"
    | _ => Resolved.malformed "array iteration domain"

structure Input (c : Context) where
  keys : List Callee
  scope : Lexical
  typed : Bool
  ty : Ground
  extent : Option Nat
  spec : Domain
  source : Piece c
  entry : Operand

def domain (c : Context) (t : Tree) (bs : Lexical) : Option (Input c) := do
  let p := site c.unit t
  let first::extra ← group t "bindings" | none
  let ref := (header first).kind == "Unary" && (header first).op == "&"
  guard (ref || (header first).kind == "Ident")
  let (typed,index) ← match extra with
    | [] => pure (false,Ground.native "int")
    | [b] => do
      if (header b).kind == "FieldValue" then
        guard ((header (← child b "field")).kind == "Ident")
        pure (true,← Interval.annotation c bs b)
      else
        guard ((header b).kind == "Ident")
        pure (false,.native "int")
    | _ => none
  let rep ← reprOf index
  let domain ← child t "expr"
  let x := Operand.visible (site c.unit domain) (← expression c bs domain)
  let ty ← x.known
  let (count,elem,role,entry) ← match ty with
    | .fixed n elem => do
      guard (fits rep n && n < 2^63)
      if ref then guard (x.indirect || x.root?.any bs.writable.contains)
      let role := if x.addressable then Wiring.Role.place true ref else .value
      pure (some n,elem,role,Switch.bit (n != 0))
    | .aggregate "soa[]" row => do
      guard (!ref && Scalars.integralType rep)
      let q := site c.unit domain
      let (op,col) ← Operand.columnLength p q x row
      let len := Operand.series op [q] [col]
      let test := Switch.test p (.native "int") .lt (.exact (.literal (.whole 0))) len
      pure (none,Columns.element row,.value,test)
    | .slice elem => do
      guard (Scalars.integralType rep)
      let len := Operand.series (Operand.viewOp p (.length elem)) [site c.unit domain] [x]
      let test := Switch.test p (.native "int") .lt (.exact (.literal (.whole 0))) len
      pure (none,elem,.value,test)
    | _ => none
  let input ← place c (site c.unit domain) x [(ty,role)]
  guard (Catalog.visible (← controlFrame c.unit t (← child t "body"))).isSome
  let names ← rangeNames c.unit t
  let value := names.head?.any (·.name != "_")
  let key := (names.drop 1).any (·.name != "_")
  let d : Domain := ⟨p,count.getD 0,elem,rep,ref,value,key⟩
  let vars := names.filter (·.name != "_")
  let keys : List Callee := vars.map (fun entry => (entry.site,c.head.key.2))
  let types := (if value then [elem] else []) ++ (if key then [index] else [])
  let writable := if ref && value then keys.take 1 else []
  let input := if ref then input.mark [.reference writable.head?]
    else if let some k := (if value then keys.head? else none) then input.mark [.bind k elem false] else input
  let frame : Catalog.Block := ⟨vars,[],[]⟩
  let env := {bs with frames := frame :: bs.frames, types := keys.zip types ++ bs.types,
                      writable := writable ++ bs.writable, jumps := ⟨some p,some p,none⟩}
  return ⟨keys,env,typed,ty,count,d,input,entry⟩

def assemble (c : Context) (t : Tree) (bs : Lexical)
    (body : Lexical → Attempt (Piece c)) : Attempt (Piece c) := do
  let p := site c.unit t
  let ⟨keys,env,typed,ty,count,d,input,entry⟩ ← domain c t bs
  let step := guarded entry true (← preceding (fun _ => input.uses) (body env) (some (entry,true)))
  guard (!step.later)
  let tag := if typed then Source.Rule.extension "loop-typed" else .inheritOdin .branch
  let code ← Layout.compose [c.head.key] p tag [input.code] []
    (fun env _ args => match args with
      | [a] =>
        let k := resume keys env step.code
        if count.isSome then run d a k else
        .bind a fun
          | [base] =>
            if let .aggregate "soa[]" row := ty then
              match Columns.count row base with
              | some n => run {d with n} (values [base]) k
              | none => Resolved.malformed "zip domain"
            else match Slot.region d.elem base with
            | some r => run {d with n := r.count} (values [.backing r.backing]) k
            | none => Resolved.malformed "slice domain"
          | _ => Resolved.malformed "slice iteration arity"
      | _ => Resolved.malformed "array iteration arity")
  return ⟨code,input.targets ++ step.targets,false,false,input.tests ++ step.tests,input.uses ++ step.uses,.unknown⟩

end Production.Standard.General.Source.Raw.Body.ArrayIteration
