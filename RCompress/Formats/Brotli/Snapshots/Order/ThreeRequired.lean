import RCompress.Formats.Brotli.Snapshots.Order.CardinalFloor

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Witness

variable {o : List Nat}

theorem coverAll (perm : o.Perm (List.range 9)) :
    (specimen.point lead).covers (specimen.point o) ∨
    (specimen.point interior).covers (specimen.point o) ∨
    (specimen.point trail).covers (specimen.point o) := by
  have h := bounds perm
  rw [points.1,points.2.1,points.2.2]
  simp only [Point.covers,Point.total]
  omega

theorem cheapest : specimen.Winner 9 2 interior := by
  refine ⟨orders.2.1,?_⟩
  intro other perm
  have size : specimen.terminal.length ≤ 8*2 := by decide +kernel
  have left : specimen.price 2 interior ≤ specimen.price 2 lead := by
    simp only [Family.price,points.2.1,points.1]
    decide +kernel
  have right : specimen.price 2 interior ≤ specimen.price 2 trail := by
    simp only [Family.price,points.2.1,points.2.2]
    decide +kernel
  rcases coverAll perm with a|b|c
  · exact Nat.le_trans left (Point.mono a size specimen.pages)
  · exact Point.mono b size specimen.pages
  · exact Nat.le_trans right (Point.mono c size specimen.pages)

theorem forced {g : Search} (ok : specimen.Good 9 g) :
    specimen.point (g .sum) = ⟨62,0⟩ ∧ specimen.point (g .body) = ⟨60,4⟩ ∧
      specimen.point (g .two) = ⟨61,2⟩ := by
  have l := ok.sum _ orders.1
  have r := ok.body _ orders.2.2
  have c := ok.two _ orders.2.1
  rw [points.1] at l
  rw [points.2.2] at r
  rw [points.2.1] at c
  simp only [Point.leftOf,Point.rightOf,Point.total] at l r
  refine ⟨?_,?_,?_⟩
  · have h := bounds (ok.perm .sum)
    cases eq : specimen.point (g .sum)
    rw [eq] at h l
    simp only [Point.mk.injEq] at *
    omega
  · have h := bounds (ok.perm .body)
    cases eq : specimen.point (g .body)
    rw [eq] at h r
    simp only [Point.mk.injEq] at *
    omega
  · have h := bounds (ok.perm .two)
    have b := c (by decide)
    cases eq : specimen.point (g .two)
    rw [eq] at h b
    simp only [Point.mk.injEq] at *
    omega

end Witness

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
