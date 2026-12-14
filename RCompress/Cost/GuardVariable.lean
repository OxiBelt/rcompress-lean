import RCompress.Cost.GuardMask

namespace RCompress.Deflate.Screen.Residual
open LZ

variable {s t : Meter}

theorem replicated (t : Token) (n : Nat) :
    total false (List.replicate n t) = n*fee false t := by
  simp [total,List.map_replicate,List.sum_replicate_nat]

theorem reaches (ok : Form s) (active : Variable s) :
    ∃ xs, Band (consume s xs) := by
  let k := max (10-s.n) ((87-s.sum)/7)
  refine ⟨List.replicate k (.lit 0),?_⟩
  rw [joined ok.small]
  simp only [Band,List.length_replicate,replicated,show fee false (.lit 0) = 7 from rfl]
  unfold k
  unfold Variable at active
  omega

theorem equalBill (a : Form s) (b : Form t) (on : Variable s) (eq : Matches s t) :
    Variable t ∧ s.sum = t.sum ∧ s.phase = t.phase := by
  obtain ⟨ts,found⟩ := reaches a on
  have same := unique (legal a ts) (legal b ts) found (eq ts)
  have active : Variable t := by
    by_cases live : Variable t
    · exact live
    obtain ⟨yes,no⟩ := partialMask (legal a ts) found
    rw [eq,independent b live] at yes no
    rw [yes] at no
    contradiction
  rw [joined a.small,joined b.small] at same
  have ca := a.small
  have cb := b.small
  simp only at same
  exact ⟨active,by omega,by omega⟩

theorem elevated (ok : Form s) (short : Bonus s) :
    ∃ ts, s.n+ts.length = 9 ∧ 81 ≤ s.sum+total false ts ∧ s.sum+total false ts ≤ 88 := by
  have cap := ok.high
  unfold Bonus at short
  by_cases high : 10*s.n ≤ s.sum+1
  · refine ⟨.lit 255::List.replicate (8-s.n) (.copy 1 3),?_⟩
    have price : total false (.lit 255::List.replicate (8-s.n) (.copy 1 3)) =
        8+(8-s.n)*10 := by
      change 8+total false (List.replicate (8-s.n) (.copy 1 3)) = _
      rw [replicated];rfl
    rw [price,List.length_cons,List.length_replicate];omega
  · refine ⟨List.replicate (9-s.n) (.copy 1 3),?_⟩
    rw [replicated,show fee false (.copy 1 3) = 10 from rfl,List.length_replicate];omega

theorem matters (a : Form s) (b : Form t)
    (short : Bonus s) (later : s.n < t.n) (charges : s.sum = t.sum) : ¬ Matches s t := by
  obtain ⟨ts,len,lo,hi⟩ := elevated a short
  let pos := 8-(consume t ts).phase
  have cut : ((consume t ts).phase+pos)%8 = 0 := by
    have := (legal b ts).small;unfold pos;omega
  intro eq
  have left : reply (consume s ts) pos = true := by
    rw [joined a.small]
    simp [reply,check,len,hi]
  rw [eq] at left
  simp only [reply,check,cut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at left
  rw [joined b.small] at left
  simp only at left
  omega

end RCompress.Deflate.Screen.Residual
