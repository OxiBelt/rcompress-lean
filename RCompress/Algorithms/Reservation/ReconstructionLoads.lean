import RCompress.Algorithms.Reservation.WideReconstruction
import RCompress.Algorithms.Reservation.MarkedOptimum

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

namespace Wide

def restore (m : Packed) :=
  let l := begin m.bits m.high
  walk m.bits ⟨m.size-1,m.high,l⟩ [] (m.size-1)

def solve (p : Budget) (v : Nat) : Option (List Nat) :=
  match buildPacked p v with
  | .error _ => none
  | .ok m => some (restore m).1.reverse

variable {p : Budget} {v : Nat} {m : Packed}

theorem restored (ok : buildPacked p v = .ok m) :
    (restore m).1 = (replay m).1 ∧
    (restore m).2.loads = (m.high+63)/64 ∧
    (restore m).2.counts = m.high/64 + corners (restore m).1.reverse := by
  obtain ⟨s,_,track,size⟩ := reference ok
  have inside : v < s.rows.size := by omega
  obtain ⟨xs,best,_⟩ := track.ok.valid v inside
  have high : m.high = fee s.rows v := by rw [track.high,last,size,Nat.add_sub_cancel]
  have ⟨holds,bill,init⟩ := initial m.bits (fee s.rows v)
  obtain ⟨seq,loads,counts⟩ :=
    walkEq track.ok.valid track.image inside best best.1.1.height holds []
  rw [List.append_nil] at seq
  dsimp only [restore]
  rw [track.size,size,Nat.add_sub_cancel,high,seq,loads,counts,
    replayEq track size best,List.reverse_reverse,bill,init,Nat.zero_add]
  exact ⟨rfl,rfl,rfl⟩

theorem exact (p : Budget) (v : Nat) : solve p v = oracle p v := by
  rw [← exactPacked,solve,solvePacked]
  cases ok : buildPacked p v with
  | error _ => rfl
  | ok m => simp only [(restored ok).1]

theorem work (ok : buildPacked p v = .ok m) :
    (restore m).2.loads ≤ m.bits.size ∧
    (restore m).2.counts ≤ m.high/64+(restore m).1.length := by
  obtain ⟨s,_,track,_⟩ := reference ok
  obtain ⟨_,words,ops⟩ := restored ok
  have upper := cornerLimit (restore m).1.reverse
  rw [List.length_reverse] at upper
  rw [words,ops,track.storage]
  omega

end Wide

end Marks

end RCompress.LZ.Reservation
