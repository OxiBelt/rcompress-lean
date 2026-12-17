import RCompress.Algorithms.Reservation.FullReplacement

namespace RCompress.LZ.Reservation.Compact

theorem discard (s : Ring) {prefixData suffix : Bytes} (nonempty : prefixData ≠ [])
    (enough : s.cells.size ≤ suffix.length) :
    (jump s prefixData.length).load suffix = s.load (prefixData++suffix) := by
  have shape := size s prefixData
  have ⟨used,valid⟩ := validAfter s nonempty
  have pos := skipped s nonempty
  rw [show s.load (prefixData++suffix) = (s.load prefixData).load suffix from
    List.foldl_append ..]
  exact overwrite (s := jump s prefixData.length) shape.symm pos (by rw [pos];exact valid)
    (Nat.zero_le _) (by rwa [shape]) enough

def compact (s : Ring) (xs : Bytes) :=
  let n := xs.length-s.cells.size
  if n = 0 then s.load xs else (jump s n).load (xs.drop n)

theorem compactEq (s : Ring) (xs : Bytes) : compact s xs = s.load xs := by
  dsimp only [compact]
  split
  · rfl
  next pos =>
    let n := xs.length-s.cells.size
    have len : (xs.take n).length = n := by rw [List.length_take];unfold n;omega
    have first : xs.take n ≠ [] := List.length_pos_iff.mp (by unfold n at *;omega)
    have last : s.cells.size ≤ (xs.drop n).length := by rw [List.length_drop];unfold n;omega
    have eq := discard s first last
    rw [len,List.take_append_drop] at eq
    exact eq

end RCompress.LZ.Reservation.Compact
