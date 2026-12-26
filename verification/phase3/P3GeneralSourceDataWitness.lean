import P3GeneralSourceCompiled

namespace Production.Standard.General.Source.Raw.Startup.Data
set_option autoImplicit false

noncomputable def original (w : ThorShipReads.World) (p : PartC.Platform) (i : Origins.Prepared) :=
  (Raw.collect w p (Requests.key i)).bind fun s => runtime s (Requests.key i)


-- The discovery depth belongs only to a finite witness. The meaning
-- of an original request does not take a depth or a supplied catalog.
def trial (p : PartC.Platform) (x : PartC.Input) (depth : Nat) : Option Program := do
  let w := Physical.effective x
  let i ← ThorShipReads.run w (Origins.prepare p (Origins.request x))
  let j := Requests.key (Reviewed.canonical i)
  guard (Compile.native p (Reviewed.canonical i))
  let img ← config p j
  let fs ← finish img (Discovery.after w (follow p j img) j.root depth)
  runtime (← Replies.index p j fs w) j

theorem witnessed {p x depth program} (hit : trial p x depth = some program) :
    ∃ i, ThorShipReads.run (Physical.effective x) (Origins.prepare p (Origins.request x)) = some i ∧
      Compile.native p (Reviewed.canonical i) ∧
      original (Physical.effective x) p (Reviewed.canonical i) = some program := by
  simp only [trial,Bind.bind,Option.bind_eq_some_iff] at hit
  obtain ⟨i,start,_,native,img,cfg,fs,files,s,indexed,ok⟩ := hit
  refine ⟨i,start,by simpa [guard] using native,?_⟩
  let j := Requests.key (Reviewed.canonical i)
  have done : (Discovery.after (Physical.effective x) (follow p j img) j.root depth).pending = [] := by
    simp [finish,guard,Option.bind_eq_some_iff] at files
    exact files.1
  have stop := Discovery.atDepth (w := Physical.effective x) (follow := follow p j img)
    (root := j.root) (n := depth) rfl (.inl done)
  dsimp only [j] at stop
  unfold original Raw.collect Raw.read
  simp only [cfg,stop,files,Bind.bind,Option.bind_some]
  exact Option.bind_eq_some_iff.mpr ⟨s,indexed,ok⟩

end Production.Standard.General.Source.Raw.Startup.Data
