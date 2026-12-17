import RCompress.Formats.Zlib.Preset.SingleRecovery

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

def legal : Token → Bool
  | .lit _ => true
  | .copy d n => decide (0 < d ∧ 3 ≤ n ∧ n ≤ 258)

def ready (t : Task) (w k : Nat) : Bool :=
  let b := Credit.bill t.tokens
  t.tokens.all legal && b.reach ≤ (Fused.policy w).window && b.size ≤ k

theorem legalEq (x : Token) :
    legal x ↔ Credit.Inside 3 258 x := by
  cases x <;> simp [legal,Credit.Inside] <;> omega

variable {t : Task} {w k : Nat} {h x : Bytes}

theorem grant (valid : Expands (Fused.policy w) h t.tokens x) (le : x.length ≤ k) :
    ready t w k := by
  obtain ⟨kinds,_,high⟩ := Credit.possible.mp ⟨_,valid⟩
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,legalEq,Credit.count valid]
  exact ⟨⟨kinds,high⟩,le⟩

theorem envelope :
    ready t w k ↔ ∃ h x, Expands (Fused.policy w) h t.tokens x ∧ x.length ≤ k := by
  constructor
  · intro go
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,legalEq] at go
    obtain ⟨⟨kinds,high⟩,le⟩ := go
    refine ⟨List.replicate (Credit.bill t.tokens).seed 0,(Credit.admitted _).mpr ?_⟩
    exact ⟨⟨kinds,by rw [List.length_replicate];exact Nat.le_refl _,high⟩,le⟩
  · rintro ⟨_,_,ok,le⟩;exact grant ok le

theorem before (go : ready t w k) :
    (positions t w).length ≤ min (min w 32768) k ∧
    (Credit.effort (Fused.policy w).window t.tokens 0).1 ≤ min t.tokens.length (min w 32768) ∧
    (Credit.effort (Fused.policy w).window t.tokens 0).2 ≤ min w 32768 := by
  obtain ⟨d,y,h,le⟩ := envelope.mp go
  have effort := Credit.budget h 0
  have low := information h
  have seed := seedLE t.tokens
  have high := (Credit.possible.mp ⟨_,h⟩).2.2
  have bound := Credit.space t.tokens
  rw [positions,Credit.planned h]
  simp only [Fused.policy,Nat.sub_zero] at effort high ⊢
  rw [Nat.min_comm 32768 w] at effort high ⊢
  exact ⟨by omega,effort⟩

end Project

end Catalogue

end RCompress.Zlib.Preset
