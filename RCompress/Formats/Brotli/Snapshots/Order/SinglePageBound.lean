import RCompress.Formats.Brotli.Snapshots.Order.AlphabetBridge

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

theorem singleton {p : Nat} {xs : List Nat} (pos : 0 < p)
    (nonempty : 0 < xs.length) (fit : xs.length ≤ p) :
    Page.splitRows p xs = [xs] := by
  have a : Page.amount p xs.length ≤ 1 :=
    (Page.minimal pos).mpr (by simpa)
  have b : ¬ Page.amount p xs.length ≤ 0 := by
    rw [Page.minimal pos,Nat.mul_zero];omega
  rw [Page.splitRows,show Page.amount p xs.length = 1 by omega]
  change [Page.chunk xs.toArray p 0] = _
  rw [Page.view,Nat.mul_zero,List.drop_zero,List.take_of_length_le fit]

theorem oversized {u : Nat} {xs : List Nat} (fit : xs.length ≤ 8*u) :
    Page.Ends.quote 0 xs ≤ Page.Ends.quote u xs := by
  by_cases z : u = 0
  · subst u;exact Nat.le_refl _
  · by_cases empty : xs.length = 0
    · rw [List.length_eq_zero_iff.mp empty]
      exact Nat.zero_le _
    · have eq := singleton (by omega : 0 < 8*u) (Nat.pos_of_ne_zero empty) fit
      simp only [Page.Ends.quote,↓reduceIte,ite_eq_right z,Page.Ends.cost,eq,List.map_singleton,
        List.sum_singleton]
      omega

theorem unpaged {u : Nat} {vs book : List UInt64} (fit : vs.length ≤ 8*u) :
    (Page.Ends.table 0 book vs).bytes ≤ (Page.Ends.table u book vs).bytes := by
  rw [Page.Ends.stored,Page.Ends.stored]
  exact Nat.add_le_add_right (oversized (by simpa [Palette.ranks])) _

end Pages

end RCompress.Brotli.Snapshots.OrderDP
