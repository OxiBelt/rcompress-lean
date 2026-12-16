import RCompress.Formats.Zstd.Templates.Schedule.Robust.DistinctMaximum

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

structure Leaders (f : State → Nat) (p : Pair) : Prop where
  value : p.height = f p.lead
  strongest : ∀ t, f t ≤ p.height
  alternative : p.next = second f p.lead

variable {f : State → Nat} {p : Pair}

theorem certify {xs : List State} (ranked : Ranked f xs p)
    (outside : ∀ t, t ∉ xs → f t = 0) : Leaders f p := by
  refine ⟨ranked.value,?_,?_⟩
  · intro t
    by_cases hit : t ∈ xs
    · exact ranked.winner t hit
    rw [outside t hit]
    exact Nat.zero_le _
  · apply Nat.le_antisymm
    · rw [ranked.rival]
      exact fun t _ ne => second_iff.mp (Nat.le_refl _) t ne
    · rw [second_iff]
      intro t ne
      by_cases hit : t ∈ xs
      · exact (ranked.rival _).mp (Nat.le_refl _) t hit ne
      rw [outside t hit];exact Nat.zero_le _

def Pair.insure (p : Pair) := credit p.lead-p.height+p.next
def Pair.decision (p : Pair) : State := if p.insure < p.height then p.lead else none
def Pair.added (p : Pair) := if p.insure < p.height then credit p.lead-p.height else 0
def Pair.limit (p : Pair) := min p.height p.insure

theorem equalMax (h : Leaders f p) : p.height = f (peak f) :=
  Nat.le_antisymm (h.value ▸ high f p.lead) (h.strongest _)

theorem tied (h : Leaders f p) (ne : p.lead ≠ peak f) :
    p.next = p.height ∧ second f (peak f) = p.height := by
  rw [h.alternative,equalMax h]
  have bound (u t : State) (diff : u ≠ t) : f t ≤ second f u :=
    second_iff.mp (Nat.le_refl _) t diff
  exact ⟨Nat.le_antisymm (second_le ..) (bound _ _ ne),
    Nat.le_antisymm (second_le ..)
      (by have := bound _ _ (Ne.symm ne);rw [← h.value,equalMax h] at this;exact this)⟩

theorem resolution (h : Leaders f p) :
    p.decision = target f ∧ p.added = extraPrice f ∧ p.limit = allowance f := by
  by_cases eq : p.lead = peak f
  · simp only [Pair.decision,Pair.insure,Pair.added,Pair.limit,h.alternative,eq,equalMax h,
      target,extraPrice,protect,premium,allowance]
    exact ⟨rfl,rfl,trivial⟩
  · obtain ⟨other,remaining⟩ := tied h eq
    have a : p.height ≤ p.insure := by unfold Pair.insure;omega
    have b : f (peak f) ≤ protect f := by unfold protect;rw [remaining,equalMax h];omega
    rw [Pair.decision,Pair.added,Pair.limit,target,extraPrice,allowance,
      ite_eq_right (Nat.not_lt_of_ge a),ite_eq_right (Nat.not_lt_of_ge b),
      ite_eq_right (Nat.not_lt_of_ge a),ite_eq_right (Nat.not_lt_of_ge b),
      Nat.min_eq_left a,Nat.min_eq_left b,equalMax h]
    exact ⟨rfl,rfl,rfl⟩

end Robust

end RCompress.Zstd.Templates.Schedule
