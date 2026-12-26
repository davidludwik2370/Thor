import P3Witness

/- A representation of proposed image settings cannot justify a native
   build on its own. Recover the consumed entry *from the final command*
   and re-interpret its files with that executable, argv and environment.
   Comparing observations avoids demanding identical internal code. -/
namespace Production.Launch
open PartC
open ThorShipCall (Call)
open ThorShipReads (run)
set_option autoImplicit false

def entry (c : Call) : Option Start.Root := do
  let verb::path::flags := c.2.1 | none
  guard (!c.1.isEmpty && !path.isEmpty && ["check","build","doc"].contains verb)
  return if flags.contains "-file" then .file path else .directory path

def read (s : Origins.Specification) (p : Platform) (cwd : String) (c : Call) (r : Start.Root) :=
  ThorShipReads.bind (Start.select r) (s.odin p ⟨r,.invoked cwd c⟩)

structure Agrees (image native : Program) : Prop where
  interfaceEq : native.abi = image.abi
  calls : ∀ i, image.accepts i ↔ native.accepts i
  traces : ∀ i, image.accepts i → ∀ o, image.behavior i o ↔ native.behavior i o

def Last (s : Origins.Specification) (platform : Platform) (cwd : String) (y : Target) (code : Program) :=
  ∃ c r earlier, y.command = some c ∧ y.launches = earlier ++ [(c,y.files)] ∧
    entry c = some r ∧ (Start.decode y.settings).map Start.Request.root = some r ∧
    run (Surface.contents y.files) (read s platform cwd c r) = some (some code)

-- Only agreement of two readings of Odin. The emitted program may be
-- wrong relative to Thor even when this law holds.
def Law (s : Origins.Specification) (cpu : Native.Processor) :=
  ∀ a x y image, s.resources a.platform x → s.scheduling a → ¬generation x →
    s.contract.raw.valid a.platform x → Native.evaluate cpu Revision.sources a x = .done y →
    s.contract.target a.platform (imageOf y) = some image →
    ∃ native, Last s a.platform x.cwd y native ∧ Agrees image native

theorem transport {src dst native y} (safe : Execution.Same src dst y)
    (agreement : Agrees dst native) : Execution.Same src native y where
  publicNames := agreement.interfaceEq.trans safe.publicNames
  host := safe.host
  contexts i h := (agreement.calls i).mp (safe.contexts i h)
  runs i h o trace := safe.runs i h o ((agreement.traces i (safe.contexts i h) o).mpr trace)
  obligations i h o needed := by
    obtain ⟨out,ran,eq⟩ := safe.obligations i h o needed
    exact ⟨out,(agreement.traces i (safe.contexts i h) out).mp ran,eq⟩

theorem handedOff {s p cwd y dst} (seen : Last s p cwd y dst) :
    ∃ c r earlier files, y.command = some c ∧ y.launches = earlier ++ [(c,y.files)] ∧
      entry c = some r ∧ Start.Complete y.files r files ∧
      run (Surface.contents y.files) (s.odin p ⟨r,.invoked cwd c⟩ files) = some (some dst) := by
  obtain ⟨c,r,earlier,command,launch,root,_,ran⟩ := seen
  simp only [read,ThorShipReads.chain,Option.bind_eq_some_iff] at ran
  obtain ⟨files,read',ok⟩ := ran
  exact ⟨c,r,earlier,files,command,launch,root,Start.selected read',ok⟩

theorem wrongEntry {s p cwd y dst c r r'}
    (actual : Target.command y = some c) (wanted : (Start.decode y.settings).map Start.Request.root = some r)
    (got : entry c = some r') (different : r ≠ r') : ¬Last s p cwd y dst := by
  rintro ⟨_,_,_,cmd,_,read',sel,_⟩
  cases actual.symm.trans cmd
  exact different (Option.some.inj (wanted.symm.trans (sel.trans (read'.symm.trans got))))

theorem stale {s p cwd y dst earlier c files}
    (previous : Target.launches y = earlier ++ [(c,files)]) (changed : files ≠ y.files) :
    ¬Last s p cwd y dst := by
  rintro ⟨_,_,_,_,last,_⟩
  have eq := congrArg List.getLast? (previous.symm.trans last)
  simp at eq
  exact changed eq.2

example : entry ("odin", ["check","two files/main.odin","-file","-out:a=b"],[]) =
    some (.file "two files/main.odin") := by decide +kernel
example : entry ("odin", ["build","two files","-define:NAME=-file"],[]) =
    some (.directory "two files") := by decide +kernel
example : entry ("odin", ["check"],[]) = none := by decide +kernel
example : entry ("odin", ["transpile","main.odin","-file"],[]) = none := by decide +kernel
example : entry ("odin", ["doc","p"],[]) = some (.directory "p") := by decide +kernel

end Production.Launch
