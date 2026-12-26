import P3StationReplay

/- Agreement at every invocation of the five-pass model, rather than
   just the successful final process. In a matched delivery, a diagnostic
   retry cannot be explained using output from another request. -/
namespace Production.Standard.Provision.Process.Driver
open PartC Native
open Delivery (Reply)
open Delivery.Child (Explained Reason Ledger)
open ThorShipCall (Call)
set_option autoImplicit false

variable {s : Station} {a : Attempt} {x : Input} {log : Native.Record} {n : Int}
    {f : Front} {i : Nat} {c : Call} {files : Tree} {b : Bundle} {t : Target}
    {image : Delivery.Routing.Image} {history : List Delivery.Invocation}

def Accounts (s : Station) (f : Front) (a : Attempt) (x : Input)
    (rows : List Delivery.Invocation) :=
  ∀ i c files, rows[i]? = some (c,files) →
    ∃ bundle why reply, files = bundle.files ++ bundle.resources ∧
      readBack s a x i c files = some reply ∧
      Reason (s.services f) a i c bundle reply.capture why

theorem extend {why : Reply} (earlier : Accounts s f a x history)
    (selected : Delivery.Routing.parse b.flags = some image)
    (cwd : image.settings.cwd = x.cwd)
    (item : Explained (s.services f) a history.length c b why) :
    Accounts s f a x (history ++ [(c,b.files ++ b.resources)]) := by
  intro k cmd tree hit
  by_cases old : k < history.length
  · rw [List.getElem?_append_left old] at hit
    exact earlier _ _ _ hit
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  simp only [List.length_append,List.length_cons,List.length_nil] at bound
  have eq : k = history.length := by omega
  subst k
  simp at hit
  obtain ⟨rfl,rfl⟩ := hit
  obtain ⟨cap,⟨img,bytes,parsed,tool,_,_,delivered⟩,reason⟩ := item
  cases Option.some.inj (parsed.symm.trans selected)
  rw [cwd] at delivered
  obtain ⟨reply,ran,rfl⟩ := Option.map_eq_some_iff.mp delivered
  exact ⟨_,_,reply,rfl,by simp [readBack,result,context,tool,ran],reason⟩

theorem accounted (steps : Ledger (s.services f) a i c b history t)
    (index : i = history.length) (selected : Delivery.Routing.parse b.flags = some image)
    (cwd : image.settings.cwd = x.cwd) (earlier : Accounts s f a x history) :
    Accounts s f a x t.launches := by
  induction steps with
  | accepted item =>
    rw [index] at item
    exact extend earlier selected cwd item
  | modules item _ ih | serial item _ ih =>
    rw [index] at item
    exact ih (by simp [index]) selected (extend earlier selected cwd item)
  | rewrite item _ ih =>
    rw [index] at item
    have carried := extend earlier selected cwd item
    obtain ⟨_,_,_,_,_,_,repair⟩ := item
    exact ih (by simp [index]) (by rw [(Delivery.Child.stable repair).1.1]; exact selected) carried

def Matched (s : Station) (f : Front) (a : Attempt) (x : Input) (t : Target)
    (log : Native.Record) (n : Int) :=
  ∀ i c files, t.launches[i]? = some (c,files) →
    ∃ bundle why reply, files = bundle.files ++ bundle.resources ∧
      Used s a x i c files log n (.done t) (some reply) ∧
      Reason (s.services f) a i c bundle reply.capture why

theorem together (steps : Ledger (s.services f) a 0 c b [] t)
    (selected : Delivery.Routing.parse b.flags = some image)
    (cwd : image.settings.cwd = x.cwd)
    (exit : Client.Exit s.tools.processor a x (.done t) log n) :
    Matched s f a x t log n := by
  have all := accounted steps rfl selected cwd (by intro i cmd tree hit; simp at hit)
  intro i cmd tree hit
  obtain ⟨bundle,why,reply,files,served,reason⟩ := all i cmd tree hit
  have seen := replay (s := s) (eraseExit (h := s.site.kernel.host) exit) hit
  rw [served] at seen
  exact ⟨bundle,why,reply,files,seen,reason⟩

end Production.Standard.Provision.Process.Driver
