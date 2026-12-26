import ThorSyntaxPacking

open ThorInput ThorSyntaxInput ThorSyntaxCodec ThorSyntaxPacket ThorFrontParse
open ThorIndexFrontend (children Row)
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

-- Independent golden bytes for the normalized record primitives. The
-- duplicate must read from slot zero. Non-ASCII strings count bytes.
example : encode (array text) ["α","α","a"] = [3,1,2,206,177,0,3,1,97] := by decide +kernel
example : decode (array text) [3,1,2,206,177,0,3,1,97] = some ["α","α","a"] := by decide +kernel
example : decode text [0] = none := by decide +kernel
example : decode text [3,1,65] = none := by decide +kernel
example : decode text [1,2,206] = none := by decide +kernel
example : decode text [1,1,206] = none := by decide +kernel
example : decode text [1,1,65,0] = none := by decide +kernel
example : decode nat [128] = none := by decide +kernel
example : encode (array nat) [127,128,16384] = [3,127,128,1,128,128,1] := by decide +kernel
example : decode (array nat) [2,1] = none := by decide +kernel
example : decode (array parentId) [3,0,1,2] = some [none,some 0,some 1] := by decide +kernel

def leaf := build "Ident" (1,2) (name := "x")
def wrapperTree := build "Paren" (1,2) [leaf] [("expr",(1,2))]
def rootTree := build "Block" (0,3) [wrapperTree,leaf,wrapperTree]
def wire := emit rootTree 0 none
example : direct 0 0 wire = [(1,(1,2)),(3,(1,2)),(4,(1,2))] := by decide +kernel
example : children wire 0 = [1,3,4] := by decide +kernel
example : children wire 1 = [2] ∧ children wire 4 = [5] := by decide +kernel
example : children wire 0 ≠ [1,2,3,4,5] ∧ children wire 0 ≠ [1,4,3] := by decide +kernel

def p := exportTree (word " x ") rootTree
def d : ThorFrontGrammar.Details := ⟨[(0,1)],[(2,3)],[(1,2)],[(1,2,3)],[],[],[]⟩
def original : Raw := (p,d)
def changed : Raw := ({p with edits := [(1,1,"mut")]},d)
def dropped : Raw := (p,{d with scopeMarks := []})
example : encode source original ≠ encode source changed := by
  intro h
  have wrong := distinct rawExact h
  revert wrong
  decide +kernel
example : encode normalized (assemble original) ≠ encode normalized (assemble dropped) := by
  intro h
  have wrong := distinct normalizedExact h
  revert wrong
  decide +kernel
example : decode normalized (encode normalized (assemble original)) = some (assemble original) :=
  (both original).2
example : ThorSyntaxEvents.run .do_tokens (· ++ [4]) [1,2]
    (ThorSyntaxEvents.fields ++ [.do_tokens]) ≠ [1,2,4] := by decide +kernel
example : ThorSyntaxEvents.run .ro_parameters (· ++ [4]) [1,2]
    (ThorSyntaxEvents.fields.erase .ro_parameters) ≠ [1,2,4] := by decide +kernel

open ThorSyntaxPacking (operands packed)
example : packed wire 0 = [1,3,4] := by decide +kernel
example : operands wire 1 [(1,2),(1,2)] = some [2,2] := by decide +kernel
example : operands wire 1 [(1,2),(2,3),(1,2)] = none := by decide +kernel
example : packed wire 4 = [5] ∧ packed wire 5 = [] := by decide +kernel
