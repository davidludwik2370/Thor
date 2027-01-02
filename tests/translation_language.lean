import ThorGrammarClosure
open ThorInput (word)
open ThorGrammarTables ThorGrammarCoverage ThorGrammarProject
open ThorGrammarSource ThorGrammarClosure ThorProjectConfig ThorProjectChoice
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- A route is not an approval. Some source cases intentionally have no
-- unambiguous normalized packet tag.
example : status (report (.packet,"Other")) = .unresolved ∧
    status (report (.sdk,"Bad_Expr")) = .malformed ∧
    status (report (.native,"AsmGroup")) = .external ∧
    status (report (.packet,"Future")) = .unknown ∧
    status (report (.native,"_StmtEnd")) = .unknown ∧
    status (report (.nativeToken,"Count")) = .unknown ∧
    status (report (.token,"B_Keyword_End")) = .unknown := by decide +kernel

def other (op : String) : ThorIndexFrontend.Row :=
  ⟨"Other",(0,1),none,"",op,0,⟨[],[]⟩⟩
example : (["break","continue","fallthrough"].map fun op => kind (other op)) =
    List.replicate 3 (.packet,"Branch") ∧ kind (other "breaks") = (.packet,"Other") ∧
    kind (other "") = (.packet,"Other") := by decide +kernel
example : nodeCases "Unary_Expr" "Not_Eq" = some ["syntax/switch"] ∧
    nodeCases "Unary_Expr" "Cmp_Eq" = some ["syntax/unary"] ∧
    nodeCases "Unary_Expr" "Lt_Eq" = some ["syntax/switch"] ∧
    compiler.lookup "EnumFieldValue" = some ["syntax/nominal","syntax/arguments"] ∧
    compiler.lookup "RangeStmt" = some ["syntax/iteration"] ∧
    tooling.lookup "Range_Stmt" = some ["syntax/iteration"] ∧
    compilerTokens.lookup "BackSlash" = some ["syntax/trivia"] ∧
    tokens.lookup "BackSlash" = none := by decide +kernel

def tag (s : String) : ThorFrontOverlay.Feature := ⟨s,(0,1),none⟩
example : feature (tag "MatrixRowMajor") = (.overlay,"MatrixRowMajor") ∧
    feature (tag "Run") = (.packet,"Run") ∧
    report (feature (tag "Block")) = none ∧
    report (feature (tag "Future")) = none := by decide +kernel

-- Same spellings must keep the context of use. A valid rule name is
-- insufficient if the requested obligation belongs to a different rule.
example : ("role/expand" ∈ contexts "**" ∧ "operator/power" ∈ contexts "**") ∧
    "edit/field-permission" ∈ contexts "erase" ∧ "edit/scoped" ∈ contexts "erase" ∧
    "options/feature" ∈ contexts "using-stmt" ∧ "options/vet" ∈ contexts "using-stmt" :=
  by decide +kernel
example : required (.contextual "role/expand" "**") ≠ required (.contextual "operator/power" "**") ∧
    plan (.contextual "role/expand" "++") = [] ∧
    plan (.judgment "expr-power" "interaction") ≠ [] ∧
    plan (.judgment "expr-power" "bogus") = [] ∧
    plan (.syntaxForm .native "Unknown") = [] := by decide +kernel

example : settings [("policy/build","debug"),("policy/build","optimized"),
    ("policy/bounds","unchecked"),("policy/assert-type","checked"),("policy/cache","cold")] ∧
    settings [("policy/fold","inactive")] = false ∧
    settings [("policy/phase","required"),("policy/fold","required")] ∧
    settings [("options/feature","using-stmt")] = false := by decide +kernel

def markerText := some (word " \t/*odin-bounds*/\n")
example : language "x.thor" false markerText = "migrated-odin" ∧
    language "x.thor" true markerText = "native-odin" ∧
    language "x.odin" false none = "native-odin" ∧
    language "x.thor" false (some (word "\n/*odin-bounds*/")) = "thor" ∧
    language "x.thor" false (some (word "/*odin-bounds*")) = "thor" := by decide +kernel

def config : Config := ⟨"linux","arm64","demo",false,[("x",.flag true),("x",.flag false)]⟩
def wrongType : Test := .config "x" (.number 0) (.number 1)
def nested : Tree Use := .seq (.rows [.syntaxForm .packet "Ident"])
  (.branch (.either (.os "linux") wrongType)
    (.branch (.config "x" (.flag true) (.flag false))
      (.rows [.syntaxForm .packet "Ident",.contextual "role/expand" "**"])
      (.rows [.judgment "expr-power" "extent"]))
    (.branch wrongType (.rows []) (.rows [.syntaxForm .sdk "Unknown"])))

example : ((cover config {} nested).1.map Prod.fst) = [
    .syntaxForm .packet "Ident",.syntaxForm .packet "Ident",.contextual "role/expand" "**",
    .judgment "expr-power" "extent",.syntaxForm .sdk "Unknown"] ∧
    ((cover config {} nested).2.map (List.map Prod.fst)) = some [
      .syntaxForm .packet "Ident",.syntaxForm .packet "Ident",.contextual "role/expand" "**"] ∧
    (cover {config with os := "darwin"} {} nested).2.isNone ∧
    ((cover config {testOnly := true} nested).2.map (List.map Prod.fst)) = some [] := by decide +kernel

example : editSymbol (word "#ro") (0,3,"") = (.contract,"edit/field-permission") ∧
    editSymbol (word "fn") (0,2,"proc") = (.contract,"edit/procedure") ∧
    editSymbol (word "fn") (0,1,"proc") = (.contract,"") ∧
    editSymbol (word ":>") (0,2,":=") = (.contract,"edit/metadata") ∧
    editSymbol (word ":>") (1,2,"=") = (.contract,"edit/immutable") ∧
    editSymbol (word "~") (0,1,"") = (.contract,"edit/scoped") := by decide +kernel

example : ThorFrontLex.scan [120,92,32,9,13,10,121] 0 =
    some [⟨[120],0⟩,⟨[121],6⟩,⟨[59],7⟩] ∧
    ThorFrontLex.scan [92] 0 = none ∧ ThorFrontLex.scan [92,32,65] 0 = none ∧
    ThorFrontGrammar.trivia 3 3 [92,32,65] = none ∧
    ThorFrontGrammar.trivia 4 4 [92,9,13,10] = some [] := by decide +kernel
example : custom ["a","b"] 119 119 = none ∧ custom ["a","b"] 119 120 = some "a" ∧
    custom ["a","b"] 119 121 = some "b" ∧ custom ["a","b"] 119 65656 = none := by decide +kernel

-- Two copies of the same file can have different parse policies.
def filesToRead : List UnitInput := [
  ("main.thor",false,markerText,{},.rows []),
  ("main.thor",true,markerText,{},.rows []),
  ("main.thor",false,none,{ignored := true},.rows [])]
example : (directory config filesToRead).map (fun f => f.2.1.map Prod.fst) =
    [[.contextual "policy/language" "migrated-odin"],
     [.contextual "policy/language" "native-odin"],
     [.contextual "policy/language" "thor"]] := by decide +kernel

example : (classifyRows [other "break",other "",other "break"]).map
    (fun p => status p.2.2.1) = [.classified,.unresolved,.classified] := by decide +kernel
example : (classifyRows [{other "" with kind := "Future"}]).map (fun p => p.2.2.2) = [[]] :=
  by decide +kernel
