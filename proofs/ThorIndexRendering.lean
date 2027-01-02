import ThorIndexExpressions
import ThorIndexDispatch

/- A branch of the ordinary subscript helper. Captures and their type
   witnesses are supplied by the enclosing helper. In the reuse case the
   base is an immutable array parameter, never a call. A caller proving the
   branch must supply the corresponding view, not reevaluate its syntax. -/
namespace ThorIndexRendering
open ThorIndexProgram ThorIndexExpressions ThorSemantics ThorEvaluation
open ThorIndex (Work lift)
open ThorTranslation (nativeLocation nativeSlice widen)
open ThorIndexPlan (Arguments)

inductive Storage | header | reference | reuse deriving DecidableEq
inductive Kind : Type → Type where
  | read : Kind Int
  | address : Kind Place
  | view (low high : Bool) : Kind View

def presence : Kind α → Bool × Bool
  | .view l h => (l,h)
  | _ => (true,false)

def addressOp : Kind α → String
  | .address => "&"
  | _ => ""

def subscript : Kind α → String → String → String
  | .view l h, a, b => (if l then a else "") ++ ":" ++ (if h then b else "")
  | _, a, _ => a

def value (a : Arguments) : Storage → String
  | .reuse => "(" ++ a.header ++ ")"
  | .reference => a.stem ++ "base^"
  | .header => a.stem ++ "base"

def saveBase (a : Arguments) : Storage → String
  | .reuse => ""
  | .reference => a.stem ++ "base := &(" ++ a.header ++ ")\n"
  | .header => a.stem ++ "base := " ++ a.header ++ "\n"

def save (a : Arguments) (hi : String) : Slot → String
  | .low => a.stem ++ "bound_0 := " ++ a.subscript ++ "\n"
  | .high => a.stem ++ "bound_1 := " ++ hi ++ "\n"

def order (kind : Kind α) := operands (presence kind).1 (presence kind).2

def render (a : Arguments) (hi loc : String) (s : Storage) (kind : Kind α) : String :=
  let v := value a s
  let part := normalized a.sequence a.len v a.stem
  saveBase a s ++ String.join ((order kind).map (save a hi)) ++
    "return " ++ addressOp kind ++ "(" ++ v ++ ")[" ++
    subscript kind (part "0" a.location (toString a.checked)) (part "1" loc (toString a.checked)) ++ "]"

-- Direct grammar, independent of the generated schedule and normalization template.
def select (a : Arguments) (v index location : String) : String :=
  a.sequence ++ ".normalize(" ++ a.len ++ "(" ++ v ++ ")," ++ a.stem ++
    index ++ "," ++ location ++ ",checked=" ++ (if a.checked then "true" else "false") ++ ")"

def grammar (a : Arguments) (hi loc : String) (s : Storage) (kind : Kind α) : String :=
  let v := value a s
  let low := a.stem ++ "bound_0 := " ++ a.subscript ++ "\n"
  let high := a.stem ++ "bound_1 := " ++ hi ++ "\n"
  let x := select a v "bound_0" a.location
  let y := select a v "bound_1" loc
  let start := "return (" ++ v ++ ")["
  saveBase a s ++ match kind with
  | .read => low ++ start ++ x ++ "]"
  | .address => low ++ "return &(" ++ v ++ ")[" ++ x ++ "]"
  | .view false false => start ++ ":]"
  | .view false true => high ++ start ++ ":" ++ y ++ "]"
  | .view true false => low ++ start ++ x ++ ":]"
  | .view true true => low ++ high ++ start ++ x ++ ":" ++ y ++ "]"

theorem spelling (a : Arguments) (hi loc : String) (s : Storage) (kind : Kind α) :
    render a hi loc s kind = grammar a hi loc s kind := by
  have flag : toString a.checked = (if a.checked then "true" else "false") := by
    cases a.checked <;> rfl
  cases kind with
  | view l h => cases l <;> cases h <;>
      apply String.toList_inj.mp <;> simp [render,grammar,order,presence,ThorIndexProgram.operands,subscript,addressOp,select,ThorIndexProgram.normalized,
        save,flag,String.join]
  | _ => apply String.toList_inj.mp <;> simp [render,grammar,order,presence,ThorIndexProgram.operands,subscript,addressOp,select,ThorIndexProgram.normalized,
        save,flag,String.join]

theorem optimized (a : Arguments) (hi loc : String) :
    render a hi loc .header .read = ThorIndexPlan.odin a := by
  rw [spelling]
  simp [grammar,select,saveBase,value,ThorIndexPlan.odin,String.append_assoc]

def expression (mode : Bounds) (b : Expr View) (i j : Expr Int) : Kind α → Expr α
  | .read => .read mode b i
  | .address => .address mode b i
  | .view l h => .range mode b l h i j

def finish (m : Bounds) : Kind α → View → Int → Int → Work α
  | .read, v,x,_ => lift (guardBounds m (ThorIndex.targetRead v x))
  | .address, v,x,_ =>
      lift (guardBounds m (ThorSemantics.bind (nativeLocation v (widen v.size x) true) (pin v)))
  | .view .., v,x,y =>
      lift (guardBounds m (nativeSlice v (widen v.size x) (widen v.size y)))

def localMode (a : Arguments) : Bounds := if a.checked then .checked else .unchecked

/-- Only admit the entire live branch, including every use of the captures,
    the correct endpoint locations and the local bounds switch. -/
def readBody (a : Arguments) (hi loc : String) (s : Storage) (kind : Kind α)
    (b : Expr View) (i j : Expr Int) (body : String) : Option (Work α) :=
  if body = grammar a hi loc s kind then
    some (ThorIndexExpressions.execute (target b) (order kind) (target i) (target j)
      (finish (localMode a) kind))
  else none

theorem exact (a : Arguments) (hi loc : String) (s : Storage) (kind : Kind α)
    (b : Expr View) (i j : Expr Int) (body : String) :
    readBody a hi loc s kind b i j body =
      some (source (expression (localMode a) b i j kind)) ↔
    body = render a hi loc s kind := by
  rw [readBody,spelling,← preserves]
  split
  · rename_i eq
    exact iff_of_true (by cases kind <;> rfl) eq
  · exact iff_of_false (by simp) (by assumption)

theorem unsigned_route (wide call migrated : Bool) :
    ThorIndexDispatch.needs migrated (if wide then .unsignedWide else
      if call then .unsignedCall else .unsigned) = (!migrated && saveUnsigned wide call) := by
  cases wide <;> cases call <;> cases migrated <;> rfl

-- Drift check on the Rust sites that supply the policy and operand renderers.
-- This is a source equality, not an operational semantics of Rust.
theorem installed : ThorIndexRoute.excerpt 24587 3403 = r###"                let mut branch = |byref: bool, reuse_array: bool| -> Result<Code> {
                    let original = if byref{this.render_address(base)?}else{this.render(base,None,false)?};
                    let value = format!("{p}base");
                    let v = if reuse_array {
                        format!("({})", original.clone().finish().text)
                    } else {
                        format!("{value}{}", if byref { "^" } else { "" })
                    };
                    let mut code = if reuse_array { vec![] } else { vec![
                        this.g(
                            format!("{value} := {}", if byref { "&(" } else { "" }),
                            base,
                        ),
                        original,
                        this.g(if byref { ")\n" } else { "\n" }, base),
                    ] };
                    for &i in index_policy::operands(bounds[0].is_some(), bounds.get(1).is_some_and(Option::is_some)) {
                        let bound = bounds[i].expect("scheduled sequence operand");
                        let rendered = this.render(bound, None, false)?;
                        code.extend([
                            this.g(format!("{p}bound_{i} := "), bound),
                            rendered,
                            this.g("\n", bound),
                        ]);
                    }
                    let mut normalized = vec![];
                    let mut native = vec![];
                    for (i, bound) in bounds.iter().enumerate() {
                        if i > 0 {
                            normalized.push(this.g(":", id));
                            native.push(this.g(":", id));
                        }
                        if let Some(bound) = bound {
                            normalized.push(this.gen(
                                index_policy::normalized(&module, &len, &v, &p, i, &this.source_location(*bound),
                                    this.checking_state(id, "bounds_check") != -1),
                                this.source.node(*bound).span,
                                "sequence-bound",
                            ));
                            native.push(this.g(format!("{p}bound_{i}"), *bound));
                        }
                    }
                    let op = if pointer { "&" } else { "" };
                    if trait_ == "true" || trait_ == "false" {
                        code.extend([
                            this.g(format!("return {op}({v})["), id),
                            if trait_ == "true" { Code::concat(normalized) } else { Code::concat(native) },
                            this.g("]", id),
                        ]);
                        code.extend(this.transfer_tail(id));
                    } else {
                        code.extend([this.g(format!("when {trait_} {{return {op}({v})["), id),
                            Code::concat(normalized), this.g("]", id)]);
                        code.extend(this.transfer_tail(id));
                        code.extend([this.g(format!("}} else {{return {op}({v})["), id),
                            Code::concat(native), this.g("]", id)]);
                        code.extend(this.transfer_tail(id));
                        code.push(this.g("}", id));
                    }
                    Ok(Code::concat(code))
                };
"### := by
  decide +kernel

end ThorIndexRendering
