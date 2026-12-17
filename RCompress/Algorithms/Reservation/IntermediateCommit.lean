import RCompress.Algorithms.Reservation.FinalOutput
import RCompress.Algorithms.Reservation.ScheduledOutcome

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

def chunks (p : Limits) (a : History) (left : Nat) : List (List Token) → Option Bytes
  | [] => some []
  | ts::rest =>
    if rest.isEmpty then finish p a left ts else
      match Batch.decode p a left ts with
      | .error _ => none
      | .ok (out,b,k) => (chunks p b k rest).map (out++·)

variable {a : History} {h : Bytes} {plan : List Nat} {p : Limits}

theorem chunksEq (ok : Holds a p.window plan h) (k : Nat) (ps : List (List Token)) :
    chunks p a k ps = bytesOf (feed p (LZ.start p h k) ps.flatten) := by
  induction ps generalizing a h k with
  | nil => rfl
  | cons ts rest ih =>
    rw [chunks,List.flatten_cons]
    split
    next last =>
      have empty : rest = [] := List.isEmpty_iff.mp last
      rw [empty,List.flatten_nil,List.append_nil,finishEq ok]
    next =>
      rw [feed_append,← Batch.observed ok]
      cases hit : Batch.decode p a k ts with
      | error e => rfl
      | ok pair =>
        obtain ⟨xs,b,left⟩ := pair
        have live := (Batch.continues ok hit).1
        have tail := ih live left
        have eq : LZ.start p (h++xs) left = ⟨b.ring.retained,left⟩ := by rw [live.retained];rfl
        rw [eq] at tail
        dsimp only [Batch.observe,LZ.chain]
        rw [tail]
        cases feed p ⟨b.ring.retained,left⟩ rest.flatten with
        | error => rfl
        | ok pair => obtain ⟨_,_⟩ := pair;rfl

end Scheduled
end RCompress.LZ.Reservation
