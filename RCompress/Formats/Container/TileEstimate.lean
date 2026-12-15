import RCompress.Formats.Container.TileRounding

namespace RCompress.Container.Tiles.Density.Interval

def floor (x : Interval) := x.low.total.log2+x.exponent

def roof (x : Interval) := x.high.step.step.step.total.log2+1+x.exponent

theorem bracket {n p : Nat} {x : Interval} (ok : Sound p x n)
    (step : 0 < n) (live : x.low.total ≠ 0) : Bounds n x.floor x.roof := by
  constructor
  · exact step
  · rw [floor,Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.log2_self_le live)) (endpoints ok).1
  · rw [roof,Nat.pow_add]
    apply Nat.le_trans (ok.hi 3)
    apply Nat.mul_le_mul_right
    have upper := Nat.le_of_lt (Nat.lt_log2_self (n := x.high.step.step.step.total))
    have same : x.high.step.step.step.total = x.high.value 3 := by
      rw [Row.total_eq,Row.next,Row.next,Row.next]
    rw [same] at upper ⊢
    exact upper

def certificate (p q : Nat) :=
  let x := atSize p q
  (decide (x.low.total ≠ 0), x.floor, x.roof)

theorem rates {p q l h : Nat} (size : 0 < q)
    (hit : certificate p q = (true,l,h)) : Bounds q l h := by
  simp only [certificate,Prod.mk.injEq,decide_eq_true_eq] at hit
  rw [← hit.2.1,← hit.2.2]
  exact bracket (sound ..) size hit.1

end RCompress.Container.Tiles.Density.Interval

namespace RCompress.Container.Tiles.Density

def estimate (n : Nat) :=
  (46218844155206350896*n + 73786976294838206463)/73786976294838206464

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem scale66 : Bounds 73786976294838206464 46218844155206350893 46218844155206350896 := by
  apply Interval.rates (p := 80) (by decide)
  decide +kernel

theorem extent {n : Nat} (ok : Room n) : n ≤ 2635249153387078799 := by
  have := ok.charge
  omega

theorem two {n : Nat} (ok : Room n) :
    width n ≤ estimate n ∧ estimate n ≤ width n + 2 := by
  have exp := envelope scale66 n
  have := extent ok
  unfold estimate
  omega

end RCompress.Container.Tiles.Density

namespace RCompress.Container.Tiles.Density

theorem estimate_sufficient (p : Policy) (s : Brotli.Standard) {n : Nat} (ok : Room n) :
    Sufficient p s n (2^estimate n) :=
  (minimum p s ok).mpr ((capacity ..).mpr (two ok).1)

theorem estimate_required {p : Policy} {s : Brotli.Standard} {n w : Nat} (ok : Room n)
    (fits : Sufficient p s n (2^w)) : estimate n ≤ w + 2 := by
  have := (capacity ..).mp ((minimum p s ok).mp fits)
  exact Nat.le_trans (two ok).2 (Nat.add_le_add_right this _)

theorem sharp : estimate 3 = width 3 + 2 := by decide +kernel

end RCompress.Container.Tiles.Density
