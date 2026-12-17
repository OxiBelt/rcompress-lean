import RCompress.Algorithms.Reservation.ScheduledPart

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Frames
open RCompress.Zstd RCompress.Zstd.SplitReplay

/-- Use the original upper bound for this whole frame. The remaining
    credit decreases exactly as the logical decoded position grows. -/
structure Live (src : Sources) (limit : Nat) (plan : List Nat) (a : History)
    (h : Bytes) (remaining : Nat) : Prop where
  holds : Holds a (ceiling src limit) plan h
  room : h.length + remaining ≤ limit

variable {src : Sources} {limit k : Nat} {plan : List Nat}
    {a : History} {h out : Bytes} {old new : Tracks} {b : Block}

theorem begin (src : Sources) (s : Strategy) (limit : Nat) :
    let setup := s.plan (ceiling src limit)
    Live src limit setup (Buffer.create setup) [] limit :=
  ⟨s.created _,by simp⟩

theorem Live.read (state : Live src limit plan a h k) (t : Tracks) (block : Block) :
    buffered src t a.ring h.length k block =
      (part src.ctx t h k block).map (fun z => (z.1.toArray,z.2)) :=
  blockEq state.holds (Nat.le_trans (Nat.le_add_right ..) state.room) _ _ _

theorem Live.advance (state : Live src limit plan a h k)
    (ok : part src.ctx old h k b = some (out,new)) :
    Live src limit plan (Batch.push a out.toArray) (h++out) (k-out.length) := by
  have hold := Batch.pushed state.holds out.toArray
  rw [List.toList_toArray] at hold
  have cost := (part_iff.mp ok).2
  have room := state.room
  exact ⟨hold,by rw [List.length_append];omega⟩

end Frames

end Scheduled
end RCompress.LZ.Reservation
