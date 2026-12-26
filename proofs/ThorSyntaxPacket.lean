import ThorFrontGrammar
import ThorSyntaxCodec

/- The complete reader projection, including the columns outside the node
   array. Keep information even when the current file uses none of it. -/
namespace ThorSyntaxPacket
open ThorIndexFrontend ThorSyntaxCodec ThorFrontParse
open ThorFrontResolve (Input)

def span := pair nat nat
theorem spanExact : Exact span := paired natExact natExact

def edges {α} (c : Codec α) : Codec (Edges α) :=
  convert (pair (array (pair text c)) (array (pair text (array c))))
    (fun x => (x.roles,x.groups)) (fun (rs,gs) => ⟨rs,gs⟩)

theorem edgesExact {α} {c : Codec α} (h : Exact c) : Exact (edges c) := by
  apply converted (paired (counted (paired textExact h)) (counted (paired textExact (counted h))))
  intro e; rfl

def parentId : Codec (Option Nat) :=
  convert nat (fun x => (x.map Nat.succ).getD 0) (fun n => if n == 0 then none else some (n-1))

theorem parentExact : Exact parentId := by
  apply converted natExact
  intro x; cases x <;> rfl

def row : Codec Row :=
  convert (pair text (pair span (pair parentId (pair text (pair text (pair signed (edges span)))))))
    (fun r => (r.kind,r.span,r.parent,r.op,r.name,r.mode,r.wire))
    (fun (k,s,p,op,n,m,w) => ⟨k,s,p,n,op,m,w⟩)

theorem rowExact : Exact row := by
  apply converted (paired textExact (paired spanExact (paired parentExact (paired textExact
    (paired textExact (paired signedExact (edgesExact spanExact)))))))
  intro r; rfl

def overlay : Codec ThorFrontOverlay.Feature :=
  convert (pair text (pair span (optional span)))
    (fun f => (f.tag,f.span,f.selector)) (fun (tag,s,b) => ⟨tag,s,b⟩)

theorem overlayExact : Exact overlay := by
  apply converted (paired textExact (paired spanExact (maybe spanExact)))
  intro f; rfl

def input : Codec Input :=
  convert (pair (array row) (pair (array overlay) (pair (array nat)
    (pair (array (pair span (array (pair text span)))) (array nat)))))
    (fun i => (i.raw,i.features,i.mutableRows,i.parts,i.promoted))
    (fun (rs,fs,ms,ps,us) => ⟨rs,fs,ms,ps,us⟩)

theorem inputExact : Exact input := by
  apply converted (paired (counted rowExact) (paired (counted overlayExact) (paired (counted natExact)
    (paired (counted (paired spanExact (counted (paired textExact spanExact)))) (counted natExact)))))
  intro i; rfl

def marks := array (pair nat span)
theorem marksExact : Exact marks := counted (paired natExact spanExact)

def packet : Codec ThorFrontParse.Packet :=
  convert (pair input (pair marks (pair (array (pair nat (pair nat text)))
    (array (pair span (pair text text))))))
    (fun p => (p.input,p.separators,p.edits,p.extras))
    (fun (i,ss,es,xs) => ⟨i,ss,es,xs⟩)

theorem packetExact : Exact packet := by
  apply converted (paired inputExact (paired marksExact (paired (counted (paired natExact
    (paired natExact textExact))) (counted (paired spanExact (paired textExact textExact))))))
  intro p; rfl

def positions : Codec ThorFrontGrammar.Details :=
  convert (pair (array span) (pair (array span) (pair (array span)
    (pair marks (pair marks (pair marks marks))))))
    (fun d => (d.comments,d.dos,d.immutables,d.scopeMarks,d.auto,d.muts,d.ro))
    (fun (cs,ds,is,ss,as,ms,rs) => ⟨cs,ds,is,ss,as,ms,rs⟩)

theorem positionsExact : Exact positions := by
  apply converted (paired (counted spanExact) (paired (counted spanExact) (paired (counted spanExact)
    (paired marksExact (paired marksExact (paired marksExact marksExact))))))
  intro d; rfl

abbrev Raw := ThorFrontParse.Packet × ThorFrontGrammar.Details
abbrev Arena := Raw × Wire × Links

def source : Codec Raw := pair packet positions
def normalized : Codec Arena := pair source (pair (array row) (array (edges nat)))

theorem rawExact : Exact source := paired packetExact positionsExact
theorem normalizedExact : Exact normalized :=
  paired rawExact (paired (counted rowExact) (counted (edgesExact natExact)))

def assemble (p : Raw) : Arena :=
  (p,ThorFrontResolve.rows p.1.input,ThorFrontResolve.links p.1.input)

theorem both (p : Raw) :
    (decode source (encode source p)).map assemble = some (assemble p) ∧
    decode normalized (encode normalized (assemble p)) = some (assemble p) := by
  rw [roundtrip rawExact,roundtrip normalizedExact]
  exact ⟨rfl,rfl⟩

end ThorSyntaxPacket
