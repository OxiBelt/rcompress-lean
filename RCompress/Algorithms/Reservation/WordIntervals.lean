import RCompress.Algorithms.Reservation.WordDistance

namespace RCompress.LZ.Reservation

namespace Marks

namespace Wide

/-- Capacity of the last nonempty word fragment below high. -/
def available (high : Nat) := (high-1)%64+1

def width (high n : Nat) := min n (available high)

def blocks (high n : Nat) :=
  if n = 0 then 0 else (high-1)/64+1-(high-n)/64

variable {high n : Nat}

theorem fitsChunk (live : 0 < n) (inside : n ≤ high) :
    0 < width high n ∧ width high n ≤ n ∧ width high n ≤ 64 ∧
    (high-width high n)/64 = (high-1)/64 ∧
    (high-width high n)%64 + width high n = available high := by
  unfold width available
  omega

theorem sameWord (live : 0 < n) (inside : n ≤ high) {i : Nat}
    (offset : i < width high n) :
    let base := high-width high n
    (base+i)/64 = (high-1)/64 ∧ (base+i)%64 = base%64+i := by
  have ⟨_,_,_,eq,rem⟩ := fitsChunk live inside
  dsimp only
  unfold available at rem
  omega

theorem splitCount (live : 0 < n) (inside : n ≤ high) :
    blocks high n = blocks (high-width high n) (n-width high n)+1 := by
  unfold blocks width available
  split <;> split <;> omega

end Wide

end Marks

end RCompress.LZ.Reservation
