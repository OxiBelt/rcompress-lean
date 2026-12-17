import RCompress.Formats.Brotli.Snapshots.LinearColumns

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

def row31 : Row :=
  ⟨4063779142687,5517124793541,3856279481273,
   5075413909499,1534946787871,2083895947581,
   3283943489976,1917055506391,579771077910,
   2183478488558,1240391835400,724098940527⟩

theorem allCounts : counts 31 = row31.cells := by
  rw [fastEq]
  have h : fast 31 = row31 := by decide +kernel
  rw [h]

theorem count31 {q : State} (ok : Valid q) : mass 31 q = read row31.cells q :=
  (countsEq _ ok).symm.trans (congrArg (fun xs => read xs q) allCounts)

theorem initial : mass 31 (0,0) = 4063779142687 :=
  count31 ⟨by decide,by decide⟩

theorem delayed : mass 31 (0,1) = 5517124793541 :=
  count31 ⟨by decide,by decide⟩

theorem largest {q : State} (ok : Valid q) {n : Nat} (h : n ≤ 31) :
    mass n q ≤ 5517124793541 := by
  have finite : ∀ i : Fin 12, read row31.cells (state i.val) ≤ 5517124793541 := by
    decide +kernel
  have here := finite ⟨slot q,(fits ok).1⟩
  simp only [(fits ok).2] at here
  exact Nat.le_trans (monotone q h) (Nat.le_trans (Nat.le_of_eq (count31 ok)) here)

theorem initialBound {n : Nat} (h : n ≤ 31) :
    mass n (0,0) ≤ 4063779142687 := Nat.le_trans (monotone _ h) (Nat.le_of_eq initial)

end RCompress.Brotli.Snapshots
