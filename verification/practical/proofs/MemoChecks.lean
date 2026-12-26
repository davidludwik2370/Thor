import MemoRead

namespace Practical.Memo.Checks
open Production Production.Journal ThorShipStore ThorShipReads
set_option autoImplicit false

def item : Key := (.evaluation,"checked")
def dep := Query.file "." "rates"
def site : PartC.Site := ("main.thor",8,12)
def reply : Reply := ⟨[6],[.io "log" [1]],[⟨"check","type",site,[],"message"⟩]⟩
def world (v : Nat) : World := fun _ => some (.data [v])
def program : Program Reply := fun _ => .ask dep fun x =>
  if x == .data [4] then .done reply else .fail
-- The first chunk by itself is valid, but targets a different configuration.
def decoder : Decode Reply
  | [1] => some ((.evaluation,"debug"),reply,[(dep,.data [4])])
  | [1,2] => some (item,reply,[(dep,.data [4])])
  | _ => none

def staged := chunks (change empty (.beginWrite "x" 1)) 1 [[1]]
def disk := change (change staged (.chunk 1 [2])) (.commit "x" 1)

theorem visible :
    Journal.read decoder staged "x" (.evaluation,"debug") (world 4) = none ∧
    Journal.read decoder disk "x" (.evaluation,"debug") (world 4) = none ∧
    Journal.read decoder disk "x" item (world 5) = none ∧
    Journal.read decoder disk "x" item (world 4) = some reply ∧
    (change (change staged .restart) (.commit "x" 1)).published "x" = none ∧
    (change staged (.commit "y" 1)).published "y" = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem provenance :
    sound program decoder disk ∧
    (Journal.choose program decoder disk "x" item (world 4)).map Reply.effects = some reply.effects ∧
    (Journal.choose program decoder disk "x" item (world 5)) = none := by
  refine ⟨?_,rfl,rfl⟩
  intro slot bytes value found decoded
  by_cases pos : slot = "x"
  · subst slot
    change some [1,2] = some bytes at found
    cases found
    change some (item,reply,[(dep,.data [4])]) = some value at decoded
    cases decoded
    exact ⟨world 4,rfl⟩
  · simp [disk,change,install,stage,staged,chunks,pos,empty] at found

-- Comparing the result bytes and dependencies alone loses information.
def dropped : Decode Reply := fun _ => some (item,{reply with effects := [],mapped := []},[(dep,.data [4])])

theorem lost :
    (Journal.read dropped disk "x" item (world 4)).map Reply.result = (run (world 4) (program item)).map Reply.result ∧
    (Journal.read dropped disk "x" item (world 4)).map Reply.effects ≠ some reply.effects ∧
    (Journal.read dropped disk "x" item (world 4)).map Reply.mapped ≠ some reply.mapped ∧
    ¬sound program dropped disk := by
  refine ⟨rfl,?_,?_,?_⟩
  · change some [] ≠ some (_::_)
    simp
  · change some [] ≠ some (_::_)
    simp
  · intro ok
    have eq := equivalent ok (slot := "x") (key := item) (w := world 4)
      (x := {reply with effects := [],mapped := []}) rfl
    have bad : some reply.effects = some [] := congrArg (Option.map Reply.effects) eq
    contradiction

end Practical.Memo.Checks

