import RCompress.Algorithms.Reservation.ScheduledPacket
import RCompress.Algorithms.Reservation.BatchAgreement

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

abbrev Output := Except Fault (Bytes × History × Nat)

def observe : Output → Except Fault (Bytes × LZ.State)
  | .error e => .error e
  | .ok (xs,b,left) => .ok (xs,⟨b.ring.retained,left⟩)

variable {p : Limits} {a b : History} {h xs : Bytes} {plan : List Nat}
    {ts : List Token} {credit left : Nat}

theorem continues (ok : Holds a p.window plan h)
    (out : decode p a credit ts = .ok (xs,b,left)) :
    Holds b p.window plan (h++xs) ∧ xs.length+left = credit ∧
      Same b (Buffer.load a xs) := by
  obtain ⟨_,valid,rfl,rfl⟩ := (succeeds ok).mp out
  have live := pushed ok xs.toArray
  rw [List.toList_toArray] at live
  exact ⟨live,by omega,congruent live (ok.load _)⟩

theorem observed (ok : Holds a p.window plan h) (credit : Nat) (ts : List Token) :
    observe (decode p a credit ts) = feed p (LZ.start p h credit) ts := by
  cases out : decode p a credit ts with
  | error e => rw [(failed ok).mp out];rfl
  | ok pair =>
    obtain ⟨data,b,left⟩ := pair
    have next := (continues ok out).1
    obtain ⟨valid,cost,_,eq⟩ := (succeeds ok).mp out
    rw [observe]
    exact (feed_iff.mpr ⟨valid,cost,by rw [next.retained,eq];rfl⟩).symm

end Batch

end Buffer

end RCompress.LZ.Reservation
