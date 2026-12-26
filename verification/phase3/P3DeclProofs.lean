import P3OutputAccount

namespace Production.Delivery.Child.Decl
open PartC
set_option autoImplicit false

-- This statement is about the projected parser data, even for grammars
-- whose construction is still missing. It leaves no discretion to
-- replace a generated declaration with a different node or block.
def Generated (parse : Missing) (p : Project) (b : Bundle)
    (file : String) (off : Nat) (info : Native) : Prop :=
  emitted p file = some info.file ∧ Physical.under info.file p.destination ∧
  ∃ bytes tree decl parent body,
    b.files.lookup info.file = some bytes ∧ read parse false bytes = some tree ∧
    tree.nodes.find? (declaration · off) = some decl ∧ decl.span.2 = info.stop ∧
    decl.parent = some parent ∧ tree.nodes[parent]? = some body ∧ body.kind = "Block" ∧
    b.origins.lookup (info.file,off,off+1) = some info.site ∧
    info.fileVet = tree.tags.any vetTag ∧ wrapper bytes tree body = some info.wrap

def Original (parse : Missing) (p : Project) (site : Site) (l : Local) : Prop :=
  ∃ raw tree row i,
    p.sources.lookup site.1 = some raw ∧ read parse (ThorFrontParse.thorMode site.1 false) raw = some tree ∧
    (row,i) ∈ tree.nodes.zipIdx ∧ row.span.1 = site.2.1 ∧
    ident raw row = some l.name ∧ l.original = (site.1,row.span) ∧
    inProcedure tree.nodes tree.nodes.length i

theorem generated {parse p b file off info}
    (hit : native parse p b file off = some info) :
    Generated parse p b file off info := by
  simp only [native,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨k,mapped,_,root,bs,bytes,t,parsed,d,found,parent,up,body,child,_,block,site,
    mappedSite,wrap,wrapperFound,rfl⟩ := hit
  have dir : Physical.under k p.destination := by
    unfold guard at root
    split at root <;> first | assumption | contradiction
  have kind : body.kind = "Block" := by
    unfold guard at block
    split at block <;> first | exact eq_of_beq (by assumption) | contradiction
  exact ⟨mapped,dir,bs,t,d,parent,body,bytes,parsed,found,rfl,up,child,kind,mappedSite,rfl,wrapperFound⟩

theorem selected {parse p b file off msg l}
    (hit : index parse p b file off msg = some l) (ok : eligible b l) :
    ∃ info, Generated parse p b file off info ∧ info.file = l.file ∧
      info.stop = l.stop ∧ info.wrap = l.wrap ∧ info.fileVet = false ∧
      Original parse p info.site l := by
  simp only [index,original,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨info,found,_,⟨raw,loaded,tree,parsed,⟨row,i⟩,lookup,name,text,rfl⟩,rfl⟩ := hit
  have member := List.mem_of_find?_eq_some lookup
  have expr := List.find?_some lookup
  have offset := eq_of_beq (Bool.and_eq_true_iff.mp expr).1
  simp only [eligible,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨info,generated found,rfl,rfl,rfl,ok.1.1.1.1,raw,tree,row,i,loaded,parsed,
    member,offset,text,rfl,ok.1.1.1.2⟩

theorem required {s a n c b cap next} (reply : (respond s a n c b cap).reply = .edits next)
    {j} (item : j ∈ (document c cap).items.getD [])
    (isError : (j.field "type").text = some "error") :
    ∃ file, ∃ l : Local, ∃ info, Generated s.parser (s.project a n b) b file l.start info ∧
      ((j.field "pos").field "file").text = some file ∧
      ((j.field "pos").field "offset").index = some l.start ∧
      info.fileVet = false ∧ Original s.parser (s.project a n b) info.site l := by
  obtain ⟨_,_,_,each⟩ := Output.everyEdit reply
  obtain ⟨l,_,file,name,loc,found,ok,_⟩ := each j item isError
  obtain ⟨info,gen,_,_,_,tag,orig⟩ := selected found ok
  exact ⟨file,l,info,gen,name,loc,tag,orig⟩

end Production.Delivery.Child.Decl
