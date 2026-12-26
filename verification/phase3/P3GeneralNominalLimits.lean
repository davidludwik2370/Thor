import P3GeneralNominalCases
import P3GeneralFieldCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 180000
set_option maxHeartbeats 450000000


-- Keep invalid sources from acquiring a successful interpretation.
-- The independent native checks separately test diagnostics and spans.
theorem distinctAssignment :
    [fieldChange nm_angle
       "add(v, 2.25)"
       "add(v, f64(2.25))",
     fieldChange nm_alias
       "show(Distance(5))"
       "show(int(5))",
     fieldChange nm_alias
       "return t * 3"
       "return int(t) * 3",
     fieldChange nm_integer
       "A(y) - x"
       "y - x",
     fieldChange nm_same
       "x == Feet(y)"
       "x == y",
     fieldChange nm_diff
       "a := Length(8)"
       "a:Length = Other(8)",
     fieldChange nm_arr
       "Meter(6)"
       "Other(6)",
     fieldChange nm_reassign
       "x = 4"
       "x = Other(4)"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem distinctImports :
    [fieldChange nm_reassign
       "x := Meter(3)"
       "x :> Meter(3)",
     fieldChange nm_timed
       "seconds(duration)"
       "seconds(i64(duration))",
     fieldChange nm_direct
       "duration_seconds(Second)"
       "duration_seconds(i64(1))",
     fieldChange nm_timed
       "return time.duration_seconds(value)"
       "return time.duration_seconds(i64(value))",
     fieldChange nm_unitsalias
       "t.duration_seconds(x)"
       "t.duration_seconds(y)",
     fieldChange nm_shadowing
       "t.duration_seconds(t.Duration(x))"
       "t.duration_seconds(x)",
     fieldChange nm_ticker
       "v := t.Duration"
       "t := 1\n    v := t.Duration",
     fieldChange nm_direct
       "Duration, Second, duration_seconds"
       "Duration, duration_seconds"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem distinctFormation :
    [fieldChange nm_timed
       "duration := time.Second"
       "duration := time.Unknown",
     fieldChange nm_units
       "time.Second,"
       "time.Duration(),",
     fieldChange nm_genericf
       "D(1.5)"
       "D(1.5,1.25)",
     fieldChange nm_directw
       "i32(-5)"
       "i32(3000000000)",
     fieldChange nm_small
       "N(255)"
       "N(256)",
     fieldChange nm_alias
       "Alias :: Distance"
       "Alias :: Other\nOther :: Alias",
     fieldChange nm_alias
       "Distance :: distinct int"
       "Distance :: distinct int\nDistance :: distinct f64",
     fieldChange nm_phase
       "x=v"
       "x=Other(7)"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

theorem distinctOutputs :
    [fieldChange nm_swap
       "a,b=b,a"
       "a,b=Other(b),a",
     fieldChange nm_timed
       "import \"core:time\""
       "import tm \"core:time\"",
     fieldChange nm_stagen
       "step(12)"
       "step(i64(12))",
     fieldChange nm_named
       "return x+3"
       "return Other(x)",
     fieldChange nm_aliasgen
       "make_value(Meter,2)"
       "make_value(Meter,Other(2))",
     fieldChange nm_nested
       "return d + 2"
       "return d + Other(2)"].all
      (fun fs => (openMain fs).isNone) := by decide +kernel

def nm_files : Files := [("clock.thor",include_str "fixtures/nominal-files/clock.thor"),
  ("main.thor",include_str "fixtures/nominal-files/main.thor")]

-- Commands read the canonical file order. Check that resolution also
-- agrees when handed an already prepared project in reverse order.
theorem nominalFiles :
    Obligations nm_files (printed ["15ns true 2"]) ∧
    confirm api requested host (input nm_files.reverse .build) 4800 = some (printed ["15ns true 2"]) ∧
    modes.all (loaded nm_files.reverse) = false ∧
    (openMain (fieldChange nm_files "t.Duration" "clk.Duration")).isNone ∧
    (openMain (fieldChange nm_files "value: clk.Duration" "value: t.Duration")).isNone := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,?_,?_,?_,?_⟩ <;> decide +kernel

def nm_addtyped : Files := [("main.thor",include_str "fixtures/nominal-addtyped/main.thor")]
def nm_typedneg : Files := [("main.thor",include_str "fixtures/nominal-typedneg/main.thor")]
def nm_floats : Files := [("main.thor",include_str "fixtures/nominal-floats/main.thor")]
def nm_round : Files := [("main.thor",include_str "fixtures/nominal-round/main.thor")]
def nm_divint : Files := [("main.thor",include_str "fixtures/nominal-divint/main.thor")]

theorem nominalRanges :
    Obligations nm_addtyped (printed ["0"]) ∧
    Obligations nm_typedneg (printed ["255"]) ∧
    Obligations nm_floats (printed ["0"]) ∧
    Obligations nm_round (printed ["0"]) ∧
    Obligations nm_divint (printed ["-3 2"]) := by
  refine ⟨fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_,fromFiles (n := 4800) ?_ ?_ ?_,
    fromFiles (n := 4800) ?_ ?_ ?_⟩ <;> decide +kernel

theorem nominalConstants :
    [fieldChange nm_addtyped "v+1" "D(255)+1",
     fieldChange nm_addtyped "v+1" "u8(255)+1",
     fieldChange nm_addtyped "v+1" "D(128)*2",
     fieldChange nm_addtyped "v+1" "u8(i16(300))",
     fieldChange nm_addtyped "v:=D(255)" "v :: D(255)",
     fieldChange nm_typedneg "-v" "-D(1)",
     fieldChange nm_typedneg "D(1)" "D(1.5)"].all
       (fun fs => (openMain fs).isNone) := by decide +kernel

theorem nominalChanges :
    confirm api requested host (input nm_late .build) 4800 ≠ some (printed ["true true"]) ∧
    confirm api requested host (input nm_diff .build) 4800 ≠ some (printed ["true true true"]) ∧
    confirm api requested host (input nm_twice .build) 4800 ≠ some (printed ["1 2"]) ∧
    confirm api requested host (input nm_latechange .build) 4800 ≠ some (printed ["7"]) ∧
    confirm api requested host (input nm_stageglobal .build) 4800 ≠ some (printed ["8 false"]) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
