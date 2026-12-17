import RCompress.Algorithms.Reservation.FrameCursor

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Frames
open RCompress.Zstd RCompress.Zstd.SplitReplay

/- Resource statements concern output history. Dictionary storage,
    entropy tables and the private current block are independent. -/
variable {s : Strategy} {src : Sources} {limit k : Nat} {a : History} {h : Bytes}

theorem Live.capacity (state : Live src limit (s.plan (ceiling src limit)) a h k) :
    let n := min src.ceiling h.length
    a.ring.used = n ∧ a.ring.cells.size ≤ min src.window limit ∧
      a.ring.cells.size ≤ 2*n ∧ a.control.bill.peak ≤ 3*n ∧ a.control.bill.writes ≤ 4*n := by
  intro n
  have ⟨held,top,stored⟩ := state.holds.size
  have room := state.room
  have limitProof := bound src limit
  have eq : min (ceiling src limit) h.length = n := by unfold n ceiling;omega
  rw [eq] at stored
  have paid := state.holds.charge
  rw [eq] at paid
  refine ⟨stored,by omega,?_⟩
  rw [held,paid]
  rcases Nat.eq_zero_or_pos n with z|live
  · rw [z,Reservation.zero]
    simp [Reservation.empty]
  · exact s.budget live (by omega)

theorem Live.after (state : Live src limit (s.plan (ceiling src limit)) a h k)
    {old new : Tracks} {b : Block} {data : Bytes}
    (hit : part src.ctx old h k b = some (data,new)) :
    let nxt := Batch.push a data.toArray
    nxt.ring.cells.size ≤ src.window ∧ nxt.ring.cells.size ≤ limit ∧
    nxt.control.bill.writes ≤ 4*(h.length+data.length) := by
  have bounds := (state.advance hit).capacity
  rw [List.length_append] at bounds
  dsimp only
  omega

end Frames

end Scheduled
end RCompress.LZ.Reservation
