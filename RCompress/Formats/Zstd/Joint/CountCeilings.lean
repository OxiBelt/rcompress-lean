import RCompress.Formats.Zstd.Joint.CountEvents

namespace RCompress.Zstd.Joined.Stored.Compact.Context
open Box

def rightEnds (u : Bool) (y : Option Nat) :=
  let n := (litKind u).witness y
  [31-n,4095-n]

theorem sameFee (u : Bool) {p q : Nat} (pos : 0 < p) (more : p ≤ q)
    (first : p < 32 ↔ q < 32) (second : p < 4096 ↔ q < 4096) :
    (litKind u).meter.pay p = (litKind u).meter.pay q := by
  rw [lit_fee,lit_fee]
  have small := Nat.min_eq_left pos
  have big := Nat.min_eq_left (show 1 ≤ q by omega)
  simp only [header,Quotient.literalHeader,small,big]
  by_cases a : p < 32
  · rw [ite_eq_left a,ite_eq_left (first.mp a)]
  · rw [ite_eq_right a,ite_eq_right (mt first.mpr a)]
    by_cases b : p < 4096
    · rw [ite_eq_left b,ite_eq_left (second.mp b)]
    · rw [ite_eq_right b,ite_eq_right (mt second.mpr b)]

theorem later (u : Bool) (y : Option Nat) {l top : Nat} (positive : 0 < l) (fit : l ≤ top) :
    ∃ q ∈ top :: rightEnds u y, l ≤ q ∧ q ≤ top ∧
      (litKind u).meter.pay ((litKind u).witness y+l) =
        (litKind u).meter.pay ((litKind u).witness y+q) := by
  let n := (litKind u).witness y
  have goal (q : Nat) (hit : q ∈ top :: rightEnds u y) (low : l ≤ q) (high : q ≤ top)
      (a : n+l < 32 ↔ n+q < 32) (b : n+l < 4096 ↔ n+q < 4096) :
      ∃ q ∈ top :: rightEnds u y, l ≤ q ∧ q ≤ top ∧
        (litKind u).meter.pay (n+l) = (litKind u).meter.pay (n+q) :=
    ⟨q,hit,low,high,sameFee _ (by omega) (by omega) a b⟩
  by_cases early : n+l < 32 ∧ 32 ≤ n+top
  · exact goal (31-n) (by simp [rightEnds,n]) (by omega) (by omega) (by omega) (by omega)
  by_cases big : n+l < 4096 ∧ 4096 ≤ n+top
  · exact goal (4095-n) (by simp [rightEnds,n]) (by omega) (by omega) (by omega) (by omega)
  exact goal top List.mem_cons_self fit (Nat.le_refl _) (by omega) (by omega)

theorem larger {i l c p : Nat} (live : Active i l c p) (u : Bool) (x y : Option Nat) :
    ∃ q ∈ (i-3*c) :: rightEnds u y, Active i q c p ∧ l ≤ q ∧
      adjustment (litKind u) x y l ≤ adjustment (litKind u) x y q := by
  unfold Active at live
  obtain ⟨q,hit,le,cap,fee⟩ := later u y (l := l) (top := i-3*c) (by omega) (by omega)
  refine ⟨q,hit,by unfold Active;omega,le,?_⟩
  have := (litKind u).meter.ordered (Nat.add_le_add_left le ((litKind u).witness x))
  rw [shifted,shifted]
  simp only [Meter.change,fee]
  omega

end RCompress.Zstd.Joined.Stored.Compact.Context
