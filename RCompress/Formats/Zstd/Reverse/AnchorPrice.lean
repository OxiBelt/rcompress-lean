import RCompress.Formats.Zstd.Reverse.AnchorAlias

namespace RCompress.Zstd.Backward.Anchor
open RCompress.Zstd.Seq

theorem log_mono {x y : Nat} (le : x ≤ y) : x.log2 ≤ y.log2 := by
  by_cases zero : x = 0
  · subst x;exact Nat.zero_le _
  have pos : y ≠ 0 := by omega
  exact (Nat.le_log2 pos).mpr (Nat.le_trans ((Nat.le_log2 zero).mp (Nat.le_refl _)) le)

theorem price_mono {x y : Nat} (le : x ≤ y) : firstPrice x ≤ firstPrice y := by
  have := log_mono le
  unfold firstPrice updateBits
  repeat' first | omega | split

def predict (b : Repeats) : List Request → List Nat
  | [] => []
  | q::qs => least b q :: predict (Zstd.move b q.distance) qs

def plain (qs : List Request) := qs.map fun q => q.distance+3

inductive Aligned : List Nat → List Nat → Prop where
  | nil : Aligned [] []
  | cons {x y : Nat} {xs ys : List Nat} : x ≤ y → Aligned xs ys → Aligned (x::xs) (y::ys)

variable {r t b : Repeats} {qs : List Request} {vs ws : List Nat}

theorem size (b : Repeats) (qs : List Request) : (predict b qs).length = qs.length := by
  induction qs generalizing b with
  | nil => rfl
  | cons _ _ ih => rw [predict,List.length_cons,ih,List.length_cons]

theorem between (live : r ∈ envelope b) (ok : Realizes r qs vs t) :
    Aligned (predict b qs) vs ∧ Aligned vs (plain qs) := by
  induction ok generalizing b with
  | nil => exact ⟨.nil,.nil⟩
  | @cons r s t q qs v vs step dist _ ih =>
    have after := envelope_step live step
    rw [dist] at after
    have tail := ih after
    have hi := step.values
    exact ⟨.cons (minimum live step dist) tail.1,.cons (show v ≤ q.distance+3 by omega) tail.2⟩

theorem monotone (ok : Aligned vs ws) : offsetPrice vs ≤ offsetPrice ws := by
  induction ok with
  | nil => exact Nat.le_refl _
  | cons low tail ih =>
    rw [offsetPrice,offsetPrice]
    apply Nat.add_le_add _ ih
    cases tail
    · exact log_mono low
    · simp only [List.cons_ne_nil,ite_false];exact price_mono low

theorem bracket (ok : Realizes r qs vs t) :
    offsetPrice (predict r qs) ≤ offsetPrice vs ∧ offsetPrice vs ≤ offsetPrice (plain qs) := by
  have ⟨lo,hi⟩ := between (envelope_self r) ok
  exact ⟨monotone lo,monotone hi⟩

end RCompress.Zstd.Backward.Anchor
