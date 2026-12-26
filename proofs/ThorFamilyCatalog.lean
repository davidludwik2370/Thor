import ThorFamilyPacket
import ThorFamilyReader

/- Connect the package-discovery reader and its separate top-level
   declaration scanner to the very same bytes as the syntax reader. -/
namespace ThorFamilyCatalog
open ThorFamilyLex (pivot symbolAt enc)
open ThorFamilyParse (raw)
open ThorScalar (File admissible)
open ThorInput (Token Tokens word)
open ThorFrontRead (tok)
open ThorFrontDiscovery (inspect edges packageAt graph)
open ThorFrontCatalog (untilSemi)
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def image (lib f) := ThorSharedRoute.input (ThorScalar.text .thor lib f)
def source (lib : Bool) (f : File) : ThorFrontDiscovery.Entry :=
  ⟨"input","pilot.thor",raw lib f⟩

def header (lib : Bool) (f : File) : ThorFrontDiscovery.Header :=
  {source := source lib f,active := true,body := (ThorFamilyLex.packet lib f).drop 3}

theorem different {s} (ok : ThorScalar.name s) (p) {k}
    (no : ThorFamilyWords.ordinary (ThorScalar.ascii k) = false) :
    tok ⟨enc s,p⟩ k = false :=
  beq_eq_false_iff_ne.mpr (ThorFamilyWords.distinct (by simp [ThorFamilyWords.ordinary,ok]) no)

theorem imports {lib f} (ok : admissible lib f) (n) :
    edges (image lib f) "input" (n+1) (header lib f).body = some ([],(header lib f).body) := by
  cases lib
  · simp only [admissible,Bool.and_eq_true_iff] at ok
    let z := symbolAt false f
    have no := different ok.1.1.1.1.2 z (k:="import") (by decide)
    change edges _ _ _ (⟨enc f.symbol,z⟩::_::_::_) = _
    rw [edges]
    simp only [no, Bool.not_false,ite_true]; rfl
  · rfl

theorem inspected {lib f} (ok : admissible lib f) :
    inspect (image lib f) (source lib f) = some (header lib f) := by
  have name : ThorInput.identifier (enc f.pkg) = true := by
    simp only [admissible,Bool.and_eq_true_iff] at ok
    have pkg := ok.1.1.1.1.1
    cases lib
    · change (f.pkg == ThorScalar.ascii "main") = true at pkg
      rw [beq_iff_eq.mp pkg]; decide
    · exact ThorFamilyPacket.identifier pkg
  have selected : ThorPackage.fileEnabled ⟨[],[],word "darwin",word "arm64"⟩
      ⟨word "input",word (("pilot.thor".dropEnd 5).toString.toLower),"pilot.thor".endsWith ".odin",raw lib f,true⟩ = true := by
    change ThorPackage.fileEnabled ⟨[],[],word "darwin",word "arm64"⟩
      ⟨word "input",word (("pilot.thor".dropEnd 5).toString.toLower),"pilot.thor".endsWith ".odin",[],true⟩ = true
    decide +kernel
  have en : ThorPackage.fileEnabled ⟨[],[],word (image lib f).system,word (image lib f).arch⟩
      ⟨word (source lib f).dir,word (((source lib f).name.dropEnd 5).toString.toLower),
        (source lib f).name.endsWith ".odin",(source lib f).raw,true⟩ = true := selected
  have shown : (source lib f).name.startsWith "." = false := by
    change "pilot.thor".startsWith "." = false
    decide +kernel
  simp only [inspect,en,shown,Bool.not_true,Bool.or_self,Bool.false_eq_true,ite_false]
  change (do
    let pkg::id::semi::rest ← ThorFrontLex.scan (raw lib f) 0 | none
    guard (tok pkg "package" && ThorInput.identifier id.text && tok semi ";")
    let (es,bs) ← edges (image lib f) "input" (rest.length+1) rest
    return (ThorFrontDiscovery.Header.mk (source lib f) true false es bs)) = _
  have scanned : ThorFrontLex.scan (raw lib f) 0 = some (ThorFamilyLex.packet lib f) :=
    ThorFamilyLex.scanned ok
  rw [scanned]
  change (do
      guard (true && ThorInput.identifier (enc f.pkg) && true)
      let (es,bs) ← edges (image lib f) "input" ((header lib f).body.length+1) (header lib f).body
      pure (ThorFrontDiscovery.Header.mk (source lib f) true false es bs)) = _
  rw [name,imports ok]; rfl

theorem one {lib f} (ok : admissible lib f) :
    packageAt (image lib f) "input" = some [header lib f] := by
  have ls : ThorFrontDiscovery.listing (image lib f) "input" = [source lib f] := by
    have files : ThorFrontDiscovery.files (image lib f) = [source lib f] := rfl
    have enabled : ThorFrontDiscovery.sourceName (source lib f).name := by
      change ThorFrontDiscovery.sourceName "pilot.thor" = true
      decide +kernel
    rw [ThorFrontDiscovery.listing,files,List.filter_cons,enabled]; rfl
  rw [packageAt,ls]
  simp only [List.isEmpty_cons,Bool.not_false,guard,ite_true,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
  change List.mapM (inspect (image lib f)) [source lib f] = _
  rw [List.mapM_cons,inspected ok]; rfl

theorem packages {lib f} (ok : admissible lib f) :
    ThorFrontGraph.packages (image lib f) "input" = some ["input"] := by
  have no : graph (image lib f) "input" = some [] := by rw [graph,one ok]; rfl
  change (graph (image lib f) "input").bind
    (fun next => ThorFrontWalk.walk (graph (image lib f)) 1 (next ++ ["input"]) ["input"]) = _
  rw [no]; rfl

theorem headers {lib f} (ok : admissible lib f) :
    ThorFrontGraph.headers (image lib f) ["input"] = some [header lib f] := by
  rw [ThorFrontGraph.headers,List.mapM_cons,one ok]; rfl

end ThorFamilyCatalog
