import RCompress.Core.PhaseTerminal
import RCompress.Core.Numbering

namespace RCompress.Wire.PhaseMap

def cap (n : Nat) := 2*(n+1)+7*(n-7)

def rank (n : Nat) : Effect → Nat
  | .linear k => k
  | .cut r z => if r.val = 0 then n+1+z else 2*(n+1)+7*z+(r.val-1)

def unrank (n i : Nat) : Effect :=
  if i ≤ n then .linear i else
  if i < 2*(n+1) then .cut 0 (i-(n+1)) else
    let k := i-2*(n+1)
    .cut ⟨k%7+1,by omega⟩ (k/7)

variable {n i : Nat} {x : Effect}

theorem count_pos (n : Nat) : 0 < cap n := by unfold cap;omega

theorem encode (fit : x.eval 0 ≤ n) :
    rank n x < cap n ∧ unrank n (rank n x) = x := by
  cases x with
  | linear k =>
    simp only [Effect.eval] at fit
    simp only [rank,unrank,cap,show k ≤ n by omega,↓reduceIte]
    exact ⟨by omega,True.intro⟩
  | cut r z =>
    simp only [Effect.eval,up] at fit
    by_cases h : r.val = 0
    · simp only [rank,unrank,cap,h,↓reduceIte,show ¬ n+1+z ≤ n by omega,
        show n+1+z < 2*(n+1) by omega]
      refine ⟨by omega,?_⟩
      congr 1
      · apply Fin.ext;exact h.symm
      · omega
    · simp only [rank,unrank,cap,h,↓reduceIte,show ¬2*(n+1)+7*z+(r.val-1) ≤ n by omega,
        show ¬2*(n+1)+7*z+(r.val-1) < 2*(n+1) by omega]
      refine ⟨by omega,?_⟩
      congr 1
      · apply Fin.ext;dsimp only;omega
      · omega

theorem decode (lt : i < cap n) :
    (unrank n i).eval 0 ≤ n ∧ rank n (unrank n i) = i := by
  unfold cap at lt
  unfold unrank
  split
  · simp [Effect.eval,rank]; assumption
  split
  · simp only [Effect.eval,rank,up,Fin.val_zero,↓reduceIte];omega
  · simp only [Effect.eval,rank,up,Nat.succ_ne_zero,↓reduceIte];omega

def numbering (n : Nat) : Numbering {x : Effect // x.eval 0 ≤ n} where
  count := cap n
  positive := count_pos _
  rank x := rank n x.val
  unrank i := ⟨_,(decode (Nat.mod_lt i (count_pos n))).1⟩
  bound x := (encode x.property).1
  decode x := by
    apply Subtype.ext
    dsimp only
    rw [Nat.mod_eq_of_lt (encode x.property).1]
    exact (encode x.property).2
  encode i lt := by
    dsimp only
    rw [Nat.mod_eq_of_lt lt]
    exact (decode lt).2

/-- Exact distinguishable effects when a fragment ends within n bits
    at phase zero. All eight query phases are available to a caller. -/
theorem minimum {m : Nat} (store : Effect → Fin m)
    (ok : ∀ x y, x.eval 0 ≤ n → y.eval 0 ≤ n →
      store x = store y → ∀ p < 8, x.eval p = y.eval p) : cap n ≤ m :=
  (numbering n).minimum (fun x => (store x.val).val)
    (fun x y eq => Subtype.ext (unique (ok _ _ x.property y.property (Fin.ext eq)))) _
    (fun x => (store x.val).isLt)

end RCompress.Wire.PhaseMap
