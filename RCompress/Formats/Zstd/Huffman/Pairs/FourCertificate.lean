import RCompress.Formats.Zstd.Huffman.Pairs.TenProbes

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

variable {a : Origin} {n : Nat} {bs : Bytes} {seen : List Nat}

/-- An accepting transcript must force acceptance of every input of
    the same length agreeing on the observed positions. -/
def Certifies (a : Origin) (n : Nat) (bs : Bytes) (seen : List Nat) :=
  ∀ other : Bytes, other.length = bs.length →
    (∀ i ∈ seen, atList other i = atList bs i) →
    (readFour (book a).alphabet n other).isSome

theorem localTests (a : Origin) (n : Nat) (bs : Bytes) :
    (readFour (book a).alphabet n bs).isSome ↔
      (6 ≤ n ∧ width n < 65536 ∧ bs.length = fourSize n) ∧
      ∀ i ∈ required n, acceptsAt n i (atList bs i) := by
  rw [proven,checkFour,Bool.and_assoc,Bool.and_eq_true,decide_eq_true_eq,allProbes]

theorem certificate (ok : (readFour (book a).alphabet n bs).isSome) :
    Certifies a n bs seen ↔ required n ⊆ seen := by
  obtain ⟨shape,seenOk⟩ := (localTests ..).mp ok
  constructor
  · intro force i member
    have small : i < bs.length := by have := within member;omega
    by_cases hit : i ∈ seen
    · exact hit
    obtain ⟨bad,no⟩ := rejects n i
    have follows : ∀ j ∈ seen, atList (bs.set i bad) j = atList bs j := by
      intro j here
      have ne : i ≠ j := by rintro rfl;contradiction
      rw [atList,List.getElem?_set,ite_eq_right ne,atList]
    have invalid := (localTests ..).mp (force _ List.length_set follows) |>.2 i member
    rw [atList,List.getElem?_set,ite_eq_left rfl,ite_eq_left small,Option.getD_some,no] at invalid
    contradiction
  · intro subset other len agree
    apply (localTests ..).mpr
    refine ⟨by omega,?_⟩
    intro i member
    rw [agree i (subset member)]
    exact seenOk i member

theorem optimum (ok : (readFour (book a).alphabet n bs).isSome) :
    Certifies a n bs (required n) ∧ (required n).length = 10 ∧
      ∀ observation, Certifies a n bs observation → 10 ≤ observation.length := by
  obtain ⟨nd,len⟩ := distinctProbes n
  refine ⟨(certificate ok).mpr (fun _ h => h),len,?_⟩
  intro observation forced
  rw [← len]
  exact nd.length_le_of_subset ((certificate ok).mp forced)

end RCompress.Zstd.Huffman.Pairs
