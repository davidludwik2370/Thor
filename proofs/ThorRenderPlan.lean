/- Ordered eligibility for Lower::render_inner. A match admits a probe, not
   necessarily a rewrite. Dynamic tests stay inside the labelled blocks. -/
namespace ThorRenderPlan

inductive Gate where
  | kind (tags : List String)
  | op (ops : List String)
  | thor
  | value

abbrev Row := String × List Gate

-- Protected operands are classified only after all early probes decline.
def early : List Row := [
  ("runtime", [.kind ["Runtime"]]),
  ("attributes", [.kind ["Attribute"], .thor]),
  ("attribute_name", [.kind ["Ident"]]),
  ("config_key", []),
  ("resource", []),
  ("blocked", []),
  ("logical", []),
  ("switch_substitution", []),
  ("witness", []),
  ("result_query", [.kind ["Call"]]),
  ("evaluated", []),
  ("source_directive", []),
  ("discard", []),
  ("fallback_list", [.kind ["FallbackList"]]),
  ("interval", [.kind ["Binary"], .op ["in", "not_in"]]),
  ("big_storage", []),
  ("pure_memory", []),
  ("panic_statement", [.kind ["ExpressionStatement"]]),
  ("conditional", []),
  ("auto_cast", [.kind ["AutoCast"]]),
  ("local_type", []),
  ("conversion", []),
  ("operands", []),
  ("procedure_name", [.kind ["Directive"]]),
  ("block", [.kind ["Block"]]),
  ("signature", [.kind ["ProcedureType"]]),
  ("field", [.kind ["Field"]]),
  ("format_scope", [])]

def typed : List Row := [
  ("struct_math", [.value]),
  ("big", [.value]),
  ("power_assignment", [.thor, .value, .kind ["Assignment"], .op ["**="]]),
  ("temporary", [.thor, .value]),
  ("return_values", [.kind ["Return"]]),
  ("switch_binding", [.value, .kind ["Declaration", "Assignment", "Return"]]),
  ("switch_value", [.kind ["SwitchExpr", "CompileSwitchExpr"]]),
  ("switch_statement", [.kind ["Switch"]]),
  ("compile_switch", [.kind ["CompileSwitch"]]),
  ("comprehension", [.kind ["Comprehension"]]),
  ("default_call", [.kind ["Call"]]),
  ("extrema", [.kind ["Call"]]),
  ("write", [.thor, .kind ["Assignment"], .value]),
  ("typed_loop", [.kind ["Range"]]),
  ("format_frame", [.kind ["Procedure"]]),
  ("checked_call", [.kind ["Call"]]),
  ("interpolation", [.kind ["Interpolation"]]),
  ("or_else", [.kind ["OrElse"]]),
  ("identifier", [.kind ["Ident"]]),
  ("iterate", [.kind ["Range"]]),
  ("set", []),
  ("array", [.kind ["Compound"]]),
  ("membership", [.kind ["Binary"], .op ["in", "not_in"]]),
  ("concatenate", [.kind ["Binary"], .op ["++"]]),
  ("power", [.kind ["Binary"], .op ["**"]]),
  ("repeat", [.kind ["Binary"], .op ["*"]]),
  ("or_panic", [.kind ["OrPanic"]]),
  ("grouping", [.kind ["Call"]]),
  ("access", [.thor, .kind ["Index", "Slice"]])]

def Gate.test (k op : String) (thor blocked : Bool) : Gate → Bool
  | .kind xs => xs.contains k
  | .op xs => xs.contains op
  | .thor => thor
  | .value => !blocked

def candidates (rows : List Row) (k op : String) (thor blocked : Bool) :=
  (rows.filter fun r => r.2.all (Gate.test k op thor blocked)).map Prod.fst

-- A guard conjunction compiled to short-circuit tests, followed by exactly
-- one labelled block. Both execution and Rust emission consume this tree.
inductive Probe where
  | run (name : String)
  | guard (condition : Gate) (body : Probe)

def compile (row : Row) := row.2.foldr Probe.guard (.run row.1)

def Probe.select (k op : String) (thor blocked : Bool) : Probe → Option String
  | .run name => some name
  | .guard g body => if g.test k op thor blocked then body.select k op thor blocked else none

theorem guards (name : String) (gs : List Gate) (k op thor blocked) :
    (compile (name, gs)).select k op thor blocked =
      if gs.all (Gate.test k op thor blocked) then some name else none := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.test k op thor blocked <;> simp [compile, Probe.select, h] at ih ⊢
    exact ih

theorem ordered (rows : List Row) (k op thor blocked) :
    ((rows.map compile).filterMap (Probe.select k op thor blocked)) =
      candidates rows k op thor blocked := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨n, gs⟩
    unfold candidates at *
    cases h : gs.all (Gate.test k op thor blocked) <;> simp [guards, h, ih]

theorem unique : ((early ++ typed).map Prod.fst).Nodup := by decide +kernel

def Gate.rust : Gate → String
  | .kind xs => "matches!($kind, " ++ String.intercalate " | " (xs.map (fun x => "\"" ++ x ++ "\"")) ++ ")"
  | .op xs => "matches!($op, " ++ String.intercalate " | " (xs.map (fun x => "\"" ++ x ++ "\"")) ++ ")"
  | .thor => "$thor"
  | .value => "!$protected"

def Probe.rust : Probe → String
  | .run name => "$" ++ name
  | .guard g body => "if " ++ g.rust ++ " { " ++ body.rust ++ " }"

def emit (name : String) (late : Bool) (rows : List Row) : String :=
  "macro_rules! " ++ name ++ " {\n    ($kind:expr, $op:expr, $thor:expr" ++
  (if late then ", $protected:expr" else "") ++ ";\n" ++
  String.join (rows.map fun row => "        " ++ row.1 ++ " $" ++ row.1 ++ ":block\n") ++
  "    ) => {{\n" ++
  String.join ((rows.map compile).map fun probe => "        " ++ probe.rust ++ "\n") ++
  "    }};\n}\npub(super) use " ++ name ++ ";\n"

def rust := "// Generated by ThorRenderPlan.lean. Regenerate with tools/check_vet_proof.py --write-render.\n" ++
  "// Arguments are immutable observations. A block may decline, return a rewrite or propagate an error.\n" ++
  emit "early" false early ++ "\n" ++ emit "typed" true typed

end ThorRenderPlan
