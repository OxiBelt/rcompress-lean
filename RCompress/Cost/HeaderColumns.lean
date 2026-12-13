import RCompress.Algorithms.HeaderPieces

namespace RCompress.Deflate.Describe
open RCompress.Deflate.Dynamic

/-- A nonzero run can see only its direct symbol and code 16.
    Code zero additionally has access to the two zero repeat tags. -/
structure Same (p q : Prices) (w : Nat) : Prop where
  direct : p w = q w
  repeatCode : p 16 = q 16
  small : w = 0 → p 17 = q 17
  large : w = 0 → p 18 = q 18

variable {p q : Prices} {w n : Nat} {prev : Option Nat} {r : Run} {rs : List Run} {b : Batch}

theorem Same.symm (h : Same p q w) : Same q p w :=
  ⟨h.direct.symm,h.repeatCode.symm,fun e => (h.small e).symm,fun e => (h.large e).symm⟩

theorem Same.symbol (h : Same p q w) (ok : r.enabled prev) (eq : r.value prev = w) :
    p r.symbol = q r.symbol := by
  by_cases low : r.symbol < 16
  · simp [Run.value,low] at eq
    rw [eq,h.direct]
  · have bound : r.symbol ≤ 18 := ok.1
    rcases (show r.symbol = 16 ∨ r.symbol = 17 ∨ r.symbol = 18 by omega) with a | a | a
    · rw [a,h.repeatCode]
    · rw [a];exact h.small (by simpa [Run.value,a] using eq.symm)
    · rw [a];exact h.large (by simpa [Run.value,a] using eq.symm)

theorem Same.transfer (h : Same p q w) (plan : Plan p prev (List.replicate n w) rs) :
    Plan q prev (List.replicate n w) rs ∧ cost p rs = cost q rs := by
  induction rs generalizing n prev with
  | nil =>
    cases n with
    | zero => exact ⟨.empty _,rfl⟩
    | succ k => rw [List.replicate_succ] at plan;obtain ⟨_,_,_,eq,_⟩ := plan.start;contradiction
  | cons r rs ih =>
    cases n with
    | zero => have := plan.nil;contradiction
    | succ n =>
      obtain ⟨u,tail,eq,enabled,rest⟩ := take_first plan
      cases eq
      obtain ⟨legal,word,size⟩ := available_iff.mp enabled
      have symbol := h.symbol legal.2.1 word
      have other : r ∈ available q prev w (n+1) :=
        available_iff.mpr ⟨⟨symbol ▸ legal.1,legal.2⟩,word,size⟩
      obtain ⟨ok,price⟩ := ih rest
      exact ⟨build_one other ok,by rw [cost_cons,cost_cons,price,charge,charge,symbol]⟩

def rate (p : Prices) (b : Batch) : Option Nat := (one p b).map Quote.price

theorem Same.better (h : Same p q b.value) (yes : rate p b = some n) :
    ∃ m, rate q b = some m ∧ m ≤ n := by
  obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp yes
  obtain ⟨plan,len⟩ := (piece_best p none b.value b.size).sound _ hit
  obtain ⟨ok,price⟩ := h.transfer plan
  obtain ⟨z,better,le⟩ := (piece_best q none b.value b.size).cover _ ok
  exact ⟨_,Option.map_eq_some_iff.mpr ⟨z,better,rfl⟩,by omega⟩

theorem Same.rate_eq (h : Same p q b.value) : rate p b = rate q b := by
  cases hp : rate p b with
  | none =>
    cases hq : rate q b with
    | none => rfl
    | some n =>
      obtain ⟨_,hit,_⟩ := h.symm.better hq
      rw [hp] at hit;contradiction
  | some n =>
    obtain ⟨m,hq,one⟩ := h.better hp
    obtain ⟨k,eq,two⟩ := h.symm.better hq
    rw [hp] at eq;cases eq
    rw [hq];exact congrArg _ (by omega)

end RCompress.Deflate.Describe
