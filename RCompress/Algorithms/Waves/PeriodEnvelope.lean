import RCompress.Algorithms.Waves.PeriodJump

namespace RCompress.LZ.Wave.Direct.Period
open Shortcut

variable {a b : Carry} {w cap d k : Nat}

theorem uniform_better (le : Better a b) (pos : 0 < k) (n : Nat) :
    Better (jump a k n) (jump b k n) := by
  induction n with
  | zero => rw [zero,zero];exact le
  | succ n ih => rw [step _ pos,step _ pos];exact ih.offer (Nat.le_refl _)

theorem optimistic (wide : 0 < w) (pos : 0 < d) (cap i n : Nat) (a : Carry) :
    Better (jump a (steady w cap d) n) (scan w a (part cap d i n)) := by
  have good := positive wide pos cap
  induction n generalizing a i with
  | zero => rw [zero];exact Better.refl _
  | succ n ih =>
    rw [front _ good,part,List.range'_succ,List.map_cons,scan,List.foldl_cons,← scan,← part]
    have low : capacity w (.back (offset cap d i)) ≤ steady w cap d := by
      rw [capacity,whole,steady];omega
    exact (uniform_better ((Better.refl a).offer low) good n).trans (ih _ _)

theorem add (a : Carry) (pos : 0 < k) (n : Nat) :
    jump (bump a) k n = bump (jump a k n) := by
  induction n with
  | zero => rw [zero,zero]
  | succ n ih =>
    rw [step _ pos,step _ pos,ih]
    by_cases use : (jump a k n).used < k <;> simp [offer,bump,use]

theorem envelope (wide : 0 < w) (pos : 0 < d) (live : 0 < a.used) (cap n : Nat) :
    let actual := transfer w cap d n a
    let cheap := jump a (steady w cap d) n
    Better cheap actual ∧ Better actual (bump cheap) := by
  have eq : copy cap d n = part cap d 0 n := by rw [copy,part,List.range_eq_range']
  dsimp only
  rw [transfer_eq _ _ wide pos live,eq]
  refine ⟨optimistic wide pos cap 0 n a,?_⟩
  cases n with
  | zero =>
    rw [zero]
    exact .inl (Nat.lt_succ_self _)
  | succ n =>
    let closed : Carry := ⟨a.issued,max a.used w⟩
    have top : Better a closed := .inr ⟨rfl,Nat.le_max_left ..⟩
    apply (top.scan w (part cap d 0 (n+1))).trans
    have valid := positive wide pos cap
    have paid : put w closed (.back (offset cap d 0)) = ⟨a.issued+1,1⟩ := by
      rw [put,offer,ite_eq_right
        (Nat.not_lt_of_ge (Nat.le_trans (Direct.cap ..) (Nat.le_max_right ..)))]
    rw [part,List.range'_succ,List.map_cons,scan,List.foldl_cons,← scan,← part,paid,
      suffix _ _ wide pos (Nat.le_refl 1),front _ valid,← add _ valid]
    apply uniform_better _ valid
    simp only [bump,offer,Better]
    split <;> dsimp only <;> omega

theorem loss (wide : 0 < w) (pos : 0 < d) (live : 0 < a.used)
    (cap n : Nat) (tail : List Op) :
    let x := scan w (transfer w cap d n a) tail
    let y := scan w (jump a (steady w cap d) n) tail
    y.issued ≤ x.issued ∧ x.issued ≤ y.issued+1 := by
  obtain ⟨low,high⟩ := envelope wide pos live cap n
  have le := (high.scan w tail).cost
  rw [raised] at le
  exact ⟨(low.scan w tail).cost,le⟩

end RCompress.LZ.Wave.Direct.Period

namespace RCompress.LZ.Wave.Direct.Period

/-- Three preceding slots remain after the first literal, but the
    nearest match byte cannot take any of them. -/
theorem gap :
    let a := Carry.mk 1 1
    transfer 4 4 1 3 a = ⟨2,3⟩ ∧ jump a (steady 4 4 1) 3 = ⟨1,4⟩ ∧
    transfer 4 4 1 4 a = ⟨2,4⟩ ∧ jump a (steady 4 4 1) 4 = ⟨2,1⟩ ∧
    (scan 4 (transfer 4 4 1 4 a) [.byte 3]).issued = 3 ∧
    (scan 4 (jump a (steady 4 4 1) 4) [.byte 3]).issued = 2 := by decide +kernel

end RCompress.LZ.Wave.Direct.Period
