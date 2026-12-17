import RCompress.Algorithms.Seeds.BorrowedGuard

namespace RCompress.LZ.Seed

variable {s : Tape} {w d : Nat} {prior h : Bytes}

theorem laneEq (ok : s.Staged w prior h) (pos : 0 < d) (fits : d ≤ s.available)
    (i : Nat) : s.back (d-i%d) = lane h d i := by
  have := Nat.mod_lt i pos
  have bound := ok.available.2
  rw [ok.read (by omega),lane,origin]
  rw [show h.length-(d-i%d) = h.length-d+i%d by omega]

theorem gatherEq (ok : s.Staged w prior h) (pos : 0 < d) (fits : d ≤ s.available)
    (offset : Nat) (ks : List Nat) :
    s.gather d offset ks = LZ.gather h d offset ks := by
  induction ks generalizing offset with
  | nil => rfl
  | cons n ks ih =>
    have eq : (fun i => s.back (d-i%d)) = lane h d := funext (laneEq ok pos fits)
    rw [Tape.gather,LZ.gather,eq,ih]

theorem lanes (ok : s.Staged w prior h) (pos : 0 < d) (fits : d ≤ s.available)
    (n width : Nat) : s.vector d n width = s.append (scalar h d n) := by
  have le := Nat.le_trans fits ok.available.2
  rw [Tape.vector,gatherEq ok pos fits,← vector_eq_scalar pos le width]
  rfl

end RCompress.LZ.Seed
