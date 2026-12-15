import RCompress.Algorithms.LastLiteral
import RCompress.Formats.Deflate.AliasLearned

namespace RCompress.Deflate.Last
open LZ Wire RCompress.Deflate.Dynamic

variable {ts : List Token} {b : Books} {out : Bytes}

theorem usable (active : Ready b.ll b.dd (Variant.Learn.sample true ts)) (out : Bytes) :
    Ready b.ll b.dd (patch ts out) ↔
      ∀ x ∈ added ts out, 0 < PrefixCode.width b.literals x.toNat := by
  induction ts generalizing out with
  | nil => exact iff_of_true active (by simp [added])
  | cons t ts ih =>
    obtain ⟨ok,rest⟩ := ready_cons.mp active
    cases t with
    | lit c =>
      rw [patch,added,ready_cons,ih rest]
      exact and_iff_right ok
    | copy d n =>
      rw [patch,added]
      by_cases last : n = 258
      · subst n
        simp only [↓reduceIte,ready_cons,ih rest,List.forall_mem_cons]
        exact and_iff_right ok
      · simp only [ite_eq_right last,ready_cons,ih rest]
        simp only [Variant.Learn.mapToken,last,and_false,↓reduceIte] at ok
        exact and_iff_right ok

theorem count (ts : List Token) (out : Bytes) :
    (added ts out).length = Variant.count258 ts ∧
    (patch ts out).length = ts.length + Variant.count258 ts := by
  induction ts generalizing out with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    cases t with
    | lit c =>
      have := ih (out.drop 1)
      rw [added,patch,Variant.count258,List.length_cons,List.length_cons];omega
    | copy d n =>
      have := ih (out.drop n)
      by_cases eq : n = 258
      all_goals
        simp only [added,patch,Variant.count258,eq,↓reduceIte,List.length_cons] at * <;> omega

end RCompress.Deflate.Last
