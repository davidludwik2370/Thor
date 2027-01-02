import ThorC15Driver

/- Execute changed source, alongside the positive proofs of the installed
   bodies. Both an unsupported change and a supported but wrong program
   must be distinguishable from the expected decision. -/
namespace C15Regression
set_option maxRecDepth 80000
set_option maxHeartbeats 16000000
set_option synthInstance.maxSize 3200

section
open ThorC15Scan
#guard stream source true ["Ident","Comment","Invalid","Increment"] false == some [true,true,true,false]
#guard stream source false ["Increment","Comment"] false == some [true,true]
#guard update (source.replace "return !thor" "return true") "Increment" true false == some true
#guard update (source.replace "return previous" "return false") "Comment" false true == some false
#guard (read (source ++ "return true")).isNone
#guard (read (source.replace "return previous" "return !previous")).isNone
end

section
open ThorC15Parse
def state : State := ⟨true,true,0,true,false,0,false,1,1⟩
#guard (read source).any fun p => evaluate p state "Mul_Mul" 8 == (8,true)
#guard (read (source.replace "return 8" "return 6")).any fun p => evaluate p state "Mul_Mul" 8 == (6,false)
#guard (read (source.replace "!p.allow_range" "p.allow_range")).isNone
#guard (read (source.replace "!= prec" "== prec")).isNone
#guard (read (source.replace "line < op" "line <= op")).isNone
#guard (read (source.replace "stop_membership &&" "stop_membership ||")).isNone
end

section
open ThorC15Escape ThorC15Digits
#guard (read (source.replace "x*base + d" "x*base - d")).isNone
#guard (read (source.replace "invalid Unicode code point" "bad code")).isNone
#guard (read (source.replace "8, 16, utf8.MAX_RUNE" "4, 16, utf8.MAX_RUNE")).any fun p =>
  (execute p 3 (ThorInput.word "U00000041")).toOption == some 5
#guard match execute installed 3 (ThorInput.word "xg0") with
  | .error (4,.illegal 103) => true
  | _ => false
#guard match execute installed 23 (ThorInput.word "U0000000") with
  | .error (31,.short) => true
  | _ => false
#guard (read (source.replace "scalar_only && " "")).isNone
#guard (execute installed 23 (ThorInput.word "uD800")).toOption == some 5
#guard match executeIn true installed 23 (ThorInput.word "uD800") with
  | .error (23,.codepoint) => true
  | _ => false
-- Count a two-byte scalar and two escapes (one escaped slash).
#guard (body installed 9 5 0 [207,128,92,120,52,49,92,92]).toOption == some 3
#guard match body installed 9 5 0 [207,128,92,120,52,71,92,113] with
  | .error (10,.illegal 71) => true
  | _ => false
#guard match body installed 9 5 0 [207,128,92,120,52] with
  | .error (10,.short) => true
  | _ => false
end

section
open ThorC15Bind
#guard (read source).any fun g => !g.test (fun a => decide (a = .initializer))
#guard (read (source.replace "!binder_header &&" "!binder_header ||")).any fun g => g.test (fun a => decide (a = .initializer))
#guard (read (source.replace "!field_input" "field_input")).any fun g => decide (g ≠ ThorFrontPolicy.policy)
#guard (read (source.replace "initializer: bool" "binder_header: bool")).isNone
#guard (read (source.replace "!initializer" "!initializer || field_input")).isNone
end

section
open ThorC15Scope
#guard (read (source.replace "ImplicitReturn" "AnotherTag")).any fun p => p.1.lookup "ImplicitReturn" == none
#guard (read (source.replace "CompileSwitch)," "Switch),")).isNone
#guard (read (source.replace "!in_body &&" "!in_body ||")).isNone
end

section
open ThorC15Index
#guard (read (implementation.replace "self.heads[reference" "self.parents[reference")).any fun p => decide (p ≠ program)
#guard (read (implementation.replace "self.parents[reference" "self.heads[reference")).any fun p => decide (p ≠ program)
#guard (read (implementation.replace "heads[p.0]" "parents[p.0]")).any fun p => decide (p ≠ program)
#guard (read (implementation.replace "id.0 != 0" "id.0 == 0")).isNone
#guard (read (implementation.replace "unwrap_or(NodeId(0))" "unwrap_or(NodeId(1))")).isNone
#guard (parentAt ([],[]) .heads (some 0)).isNone
#guard parentAt ([],[]) .heads none == some 0
end

section
open ThorC15Lookup
#guard (read (source.replace "site.start >= node.span.end," "site.start > node.span.end,")).isNone
#guard (read (source.replace "&& self.active_definition(symbol.reference)" "|| self.active_definition(symbol.reference)")).isNone
#guard (read (source.replace "ids.iter().find(|id|" "ids.iter().rev().find(|id|")).isNone
#guard (read (source.replace "opens as is_scope" "opens as old_scope")).isNone
#guard (read (source.replace "                        ordered," "                        owner == NodeId(0),")).any fun args =>
  let values := pass args (fun a => decide (a = .fileScope))
  values .ordered && values .fileScope
#guard !grand [] 0 0
#guard (read (source.replace "parent) == Some(owner)" "parent) != Some(owner)")).isNone
-- Two eligible bindings in the same bucket, only the second active.
def localDefs : List ThorFrontResolve.Binding := [⟨0,1,2,"n"⟩,⟨0,3,4,"n"⟩]
#guard (probe ThorFrontPolicy.params ThorFrontPolicy.policy [] [] [] (fun b => b.decl ≠ 1)
  localDefs 5 0 "n").any fun b => b.declaration == 3 && b.slot == 4
#guard (probe ThorFrontPolicy.params ThorFrontPolicy.policy [] [] [] (fun _ => false)
  localDefs 5 0 "n").isNone
end

section
open ThorC15Cursor
#guard !readDefault (source.replace "error(t, offset, \"illegal character" "error(t, t.offset, \"illegal character")
#guard !readDefault (source.replace "t.offset-offset == 1" "t.offset-offset <= 3")
#guard !readDefault (source.replace "offset := t.offset" "offset := t.read_offset")
#guard collect 9 [239,191,189,192,128,244,143,191,191] ==
  [(65533,3),(65533,1),(65533,1),(1114111,4)]
#guard collect 7 [237,160,128,244,144,128,128] == List.replicate 7 (65533,1)
#guard replay installed 0 [239,187,191,0] [some 1,none,some 0,none,none] ==
  ([(0,1),(65279,3),(0,1),(0,1),(0,0)],[(3,"illegal character NUL")])
#guard (read (source.replace "return r,w" "error(t,t.offset,msg)")).isNone
#guard (read (source.replace "t.offset > 0" "t.offset >= 0")).isNone
#guard (read (source.replace "t.read_offset += w" "t.read_offset += 1")).isNone
#guard (read (source.replace "illegal character NUL" "wrong")).any fun m =>
  (run m 7 [(0,1)] [none]).2 == [(7,"wrong")]
#guard (run installed 0 [(65279,3),(65533,3),(65533,1),(0,1),(65279,3)]
    [some 2,some 2,none,none,some 0,none,none,none,none,none]).2 ==
  [(6,"illegal UTF-8 encoding"),(7,"illegal character NUL"),(8,"illegal byte order mark")]
end

#print axioms ThorC15Driver.fromRequest
end C15Regression
