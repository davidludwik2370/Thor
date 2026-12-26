import ThorC1ScanBoundary

open ThorInput ThorC15Cursor
set_option maxRecDepth 90000
set_option maxHeartbeats 32000000

-- An overlapping delimiter would accept an unterminated comment.
section
open ThorC1Comments
def overlap := source.replace "\t\t\t\tadvance_rune(t)\n\t\t\t\tnest += 1" "\t\t\t\tnest += 1"
def missing := word " /*/ */"
#guard program overlap == some (false,true)
#guard (program overlap).any fun p => run p missing.length missing 2 1 == some (9,[])
#guard (program source).any fun p => (run p missing.length missing 2 1).isNone
#guard (program source).any fun p =>
  run p 13 (missing ++ word " */x") 2 1 == some (12,[120])
#guard (program (source.replace "nest -= 1" "nest -= 2")).isNone
#guard (program (source.replace "ch == '/' && t.ch == '*'" "ch == '/' && t.ch == '/'")).isNone
#guard (program (source.replace "lit = scan_comment(t)" "lit = missing(t)")).isNone
#guard (program (source.replace "t.ch != '\\n' && t.ch >= 0" "t.ch >= 0")).isNone
end

section
open ThorC1Position
def sample := word "one\ntwo\n"
def moved := walk sample
def stale := source.replace "if offset < start {" "if false {"
#guard (program stale).map (fun fix => locate fix moved [111]) == some (3,-6)
#guard (program source).map (fun fix => locate fix moved [111]) == some (1,2)
#guard (program source).map (fun fix => locate fix moved sample) == some (3,1)
#guard (program (source.replace "start = i+1" "start = i")).isNone
#guard (program (source.replace "column = offset-start+1" "column = offset-start")).isNone
end

section
open ThorC1Leading
def initialBOM := [239,187,191]
#guard (readInit source).map (fun skip => init skip initialBOM) == some 3
#guard (readInit (source.replace "if t.ch == utf8.RUNE_BOM {" "if false {")).map
  (fun skip => init skip initialBOM) == some 0
#guard actions [239,187] == [none]
#guard actions (initialBOM ++ initialBOM) == [none,none]
#guard (readInit (source.replace "t.line_offset = 0" "t.line_offset = 1")).isNone
#guard (readInit (source.replace "case ' ', '\\t', '\\r', '\\n':" "case ' ', '\\t', '\\r':")).isNone
#guard (readInit (source.replace "if t.ch == '!' {" "if t.ch == '?' {")).isNone
#guard (scan source (word "#!" ++ [0])).isNone
#guard (scan source (word "/*" ++ [0] ++ word "*/")).isNone
end

section
open ThorC1ScanBoundary
def ex := ThorC15Scan.source
#guard (readPlus (source.replace "next_semicolon(kind, t.thor," "next_semicolon(kind, true,")).isNone
#guard (readPlus (source.replace "kind = .Increment" "kind = .Add")) == some "Add"
#guard pair (source.replace "kind = .Increment" "kind = .Add") ex false true 3 == some [⟨[43,43],3⟩]
#guard pair source (ex.replace "return !thor" "return true") true false 0 ==
  some [⟨[43,43],0⟩,⟨[59],2⟩]
#guard pair source ex true true 7 == some [⟨[43,43],7⟩]
#guard pair source ex false false 7 == some [⟨[43,43],7⟩,⟨[59],9⟩]
end

#print axioms ThorC1ScanBoundary.fromRequest

open ThorC1ScanBoundary ThorC1ScanBoundary.Surface
open ThorFrontDiscovery (Entry Image)
set_option synthInstance.maxSize 3200

def demoEntry (raw : Bytes) (file := "main.thor") : Entry := ⟨"demo",file,raw⟩
def project (e : Entry) : Image := ⟨[e],[],[],"darwin","arm64",false⟩
def view (e : Entry) (forced := false) := Physical.observe (project e) e forced
def represented (e : Entry) :=
  (ThorFrontDiscovery.inspect (project e) e).any (·.active) &&
  (view e).any (fun v => (v.tree.bind Prod.snd).isSome) &&
  (ThorC1Bindings.read (project e) "demo" []).isSome

def demo := word "package main\nmain :: proc() {}\n"
def bomDemo := demoEntry ([239,187,191] ++ demo)
def hashDemo := demoEntry (word "#! /usr/bin/env thor\n" ++ demo)
-- Check the request path through actual binding selection. The previous
-- file-only examples could pass even while discovery returned none.
example : represented bomDemo = true := by decide +kernel
example : represented hashDemo = true := by decide +kernel
#guard represented (demoEntry ([239,187,191] ++ word "#! run\r\n#+build darwin\n" ++ demo))
#guard represented (demoEntry ([239,187,191] ++ demo) "file.odin")
#guard (view hashDemo).any fun v => v.positions == some [(0,20)]
#guard (view bomDemo).any fun v => v.positions == some [] && v.tags.offset == 3
#guard (view hashDemo true).any fun v => !v.thor
#guard (view (demoEntry demo "main.odin")).any fun v => !v.thor
#guard (view (demoEntry (word "#!test\n#+build linux\n\"unterminated"))).any fun v =>
  !v.tags.active && v.pieces.isNone && (v.tree.any fun p => p.2.isNone)
#guard (view (demoEntry (word "#!test\n#+build darwin\n\"unterminated"))).any fun v =>
  v.tags.active && v.pieces.isNone && v.tree.isNone
#guard (view (demoEntry (word "#!test\n#+build darwin"))).isNone
#guard !represented (demoEntry (word "#!bad" ++ [0] ++ word "\n" ++ demo))
#guard !represented (demoEntry ([239,187,191,239,187,191] ++ demo))
#guard !represented (demoEntry (word " //\n" ++ [239,187,191] ++ demo))

def window (raw : Bytes) (thor insert : Bool) (prev := false) (eof := true) :=
  fragment ⟨thor,insert⟩ ⟨⟨0,1,0⟩,prev⟩ raw eof
#guard (window [43,43] false true false false).any fun w =>
  w.final.previous && w.tokens == [⟨[43,43],0⟩]
#guard (window [43,43] true true false false).any fun w => !w.final.previous
#guard (window [10] true true true false).any fun w =>
  w.tokens == [⟨[59],0⟩] && w.final == ⟨⟨1,2,1⟩,false⟩
#guard (window [10] true false true).isNone
#guard (window (word "/* \\ */") false true true false).any fun w => w.final.previous
#guard (fragment ⟨false,true⟩ ⟨⟨7,2,3⟩,true⟩ (word " ++\r\n") false).any fun w =>
  w.tokens == [⟨[43,43],8⟩,⟨[59],11⟩] && w.final == ⟨⟨12,3,12⟩,false⟩
#guard issues 9 [239,187,191,10,0,255] ==
  [(9,"illegal byte order mark"),(13,"illegal character NUL"),(14,"illegal UTF-8 encoding")]
#guard (fragment ⟨true,true⟩ ⟨⟨9,2,8⟩,false⟩ [239,187,191,120] true).isNone
#guard (window (word "f\"{v}\"") false true).isNone
#guard (window (word "f\"{v}\"") true true).isSome
#print axioms ThorC1ScanBoundary.Physical.agreement
#print axioms ThorC1ScanBoundary.Surface.increment

-- Neither a corrupted read of the native loop nor a truncated comment
-- delimiter test is evidence for the installed selection pass.
#guard (Prologue.policy (Prologue.mainSource.replace "tok.kind == .Package ||" "false ||") source).isNone
#guard Prologue.policy Prologue.mainSource
    (source.replace "if next == '/' || next == '*' {" "if next == '/' {") == some (true,false)
#guard Prologue.width (true,true) (word "#+lazy/*x*/") == 6
#guard Prologue.width (true,false) (word "#+lazy/*x*/") == 11
#guard (Prologue.read Prologue.target true (Prologue.sample true)).any fun r => r.2.active
#guard (Prologue.read Prologue.target false (word "packagex\n")).isNone
#guard (Prologue.read Prologue.target false (word "/* open\npackage x")).isNone
#guard (Prologue.read Prologue.target false (word "//" ++ [255] ++ word "\n" ++ demo)).isNone
#guard (view (demoEntry (word "//" ++ [255] ++ word "\n" ++ demo))).any fun v =>
    (v.surface true).isNone && v.issues == [(2,"illegal UTF-8 encoding")]
#guard (window (word "#! \"\nname") true true).any fun r => r.comments == [(0,4)]
#print axioms ThorC1ScanBoundary.Prologue.requiresEvents
