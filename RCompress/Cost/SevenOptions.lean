import RCompress.Algorithms.NumberSearch

namespace RCompress.Deflate.Describe.Number
open RCompress.Deflate.Dynamic (Metadata)

theorem seven (p : Prices) (w : Nat) (seed : Bool) (n : Nat) :
    (menu p w seed n).length ≤ 7 := by
  rw [menu]
  split
  · split
    · simp
    · exact Nat.succ_le_succ (six ..)
  · exact Nat.le_trans (six ..) (by decide)

theorem single {p : Prices} {w n : Nat} (seed : Bool) (positive : w ≠ 0) :
    (menu p w seed n).length ≤ 1 := by
  have off : ¬Range p w n := fun h => positive h.1
  rw [menu,ite_eq_right off]
  apply Nat.le_trans (List.length_filter_le ..)
  simp [lanes,positive]

theorem immediate {p : Prices} {w n : Nat} (seed : Bool)
    (live : Range p w n) (done : skip p n) :
    solve p w seed n = some (pureLong n) := by
  rw [solve,menu,ite_eq_left live,ite_eq_left done]
  rfl

def upperExample : Metadata := ⟨257,1,[3,5,7,6,1,2,4,7],by decide +kernel⟩

theorem seven_reached : upperExample.valid .complete ∧
    (menu (prices upperExample) 0 false 148).length = 7 ∧
    (menu (prices upperExample) 0 false 148).Nodup := by
  unfold Metadata.valid;decide +kernel

end RCompress.Deflate.Describe.Number
