import RCompress.Algorithms.AdlerPattern

namespace RCompress.Adler.Recover

theorem general_eq {h : Bytes} {j i : Nat}
    (fit : j+256 < h.length) (lt : i < 256) (odd : i%2 = 1) :
    general ((Pattern.wide j i).mask h) j i (digest h) = h := by
  have a : j < h.length := by omega
  have b : j+i < (zeroAt h j).length := by rw [zero_size];omega
  have c : j+256 < (zeroAt (zeroAt h j) (j+i)).length := by simpa
  have y : peek (zeroAt h j) (j+i) = peek h (j+i) := different a (by omega) (by omega)
  have z : peek (zeroAt (zeroAt h j) (j+i)) (j+256) = peek h (j+256) :=
    (different b (by simpa) (by omega)).trans (different a fit (by omega))
  have gap : raw start h = plus (raw start ((Pattern.wide j i).mask h))
      (plus (plus (addend j (peek h j)) (addend (j+i) (peek h (j+i))))
        (addend (j+256) (peek h (j+256)))) := by
    rw [point a,point b,point c,y,z]
    simp only [Pattern.mask,Pattern.positions,List.foldl_cons,List.foldl_nil,plus]
    congr 1 <;> omega
  have hx := (peek h j).toNat_lt
  have hy := (peek h (j+i)).toNat_lt
  have hz := (peek h (j+256)).toNat_lt
  have low : (peek h j).toNat+(peek h (j+i)).toNat+(peek h (j+256)).toNat < modulus := by
    unfold modulus;omega
  have e := decoded (j+1) lt odd hx hy hz
  simp only [general,change gap,reduce,plus,addend,Nat.mod_eq_of_lt low,
    show j+i+1 = j+1+i by omega,show j+256+1 = j+1+256 by omega,e,UInt8.ofNat_toNat]
  simp only [Pattern.mask,Pattern.positions,List.foldl_cons,List.foldl_nil]
  rw [← z,returned c,← y,returned b,returned a]

theorem Pattern.restores {p : Pattern} {h : Bytes} (ok : p.OK h.length) :
    p.patch (p.mask h) (digest h) = h := by
  cases p with
  | plain => rfl
  | single => exact one ok
  | adjacent => exact two ok
  | wide j i =>
    obtain ⟨fit,lt,odd⟩ := ok
    rw [patch];split
    next eq => subst i;exact restoreThree fit
    next => exact general_eq fit lt odd

theorem Pattern.distinct {p : Pattern} {n : Nat} (ok : p.OK n) :
    p.positions.Nodup ∧ p.positions.length ≤ 3 ∧ ∀ i ∈ p.positions, i < n := by
  cases p <;> simp [Pattern.positions,Pattern.OK] at * <;> omega

end RCompress.Adler.Recover
