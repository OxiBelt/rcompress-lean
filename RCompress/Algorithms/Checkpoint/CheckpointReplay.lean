import RCompress.Algorithms.Checkpoint.GroupSurvey
import RCompress.Algorithms.Checkpoint.CompactRestore
import RCompress.Algorithms.Seeds.BorrowedPackets

namespace RCompress.LZ.Checkpoint
open Credit

def replay (e : Tape.Engine) (p : Limits) (r : Nat) (a : Array UInt8) (k : Nat)
    (groups : List (List Token)) : Except Fault (Bytes × State) :=
  match inspect p a.size k Credit.empty groups with
  | .error f => .error f
  | .ok s =>
    let l := arrange a.size (min r p.window) s groups.flatten
    let history := l.openKey (l.save a)
    let base := (Seed.compact p.window history.toArray).base
    restrict (min r p.window) (Seed.view (Seed.segments e p base k groups))

theorem trim (p : Limits) (r : Nat) (h : Bytes) (k : Nat) (ts : List Token) :
    stream p r h k ts = stream p (min r p.window) h k ts := by
  rw [stream,stream]
  cases hit : feed p (start p h k) ts with
  | error => rfl
  | ok z =>
    obtain ⟨x,last⟩ := z
    have le := (feed_bounds hit).2.2
    have same : last.history.length-r = last.history.length-min r p.window := by omega
    simp only [restrict,retain,same]

theorem replayEq {e : Tape.Engine} (cap : Seed.Capable e)
    (p : Limits) (r : Nat) (a : Array UInt8) (k : Nat) (groups : List (List Token)) :
    replay e p r a k groups = stream p r a.toList k groups.flatten := by
  rw [replay,grouped,trim p r]
  cases hit : survey p a.size k groups.flatten with
  | error f =>
    rw [← Array.length_toList (xs := a)] at hit
    rw [stream,rejected.mp hit]
    rfl
  | ok s =>
    rw [← Array.length_toList (xs := a)] at hit
    obtain ⟨rfl,x,ok,room⟩ := allowed.mp hit
    dsimp only
    rw [Seed.segmentsEq cap (Seed.staged _ _).1,List.toList_toArray]
    exact ((streamIff ok (Nat.min_le_right ..) room).mpr (layoutRestore ok _)).symm

end RCompress.LZ.Checkpoint
