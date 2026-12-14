import RCompress.Prefix.BookKeys

namespace RCompress.PrefixCode.Threshold
open Numerals Zstd.Huffman

theorem leaves {ws : List Nat} (ok : Full ws) {k r : Nat} (endAt : k+r = 10) :
    2*openAt ws k + (trace ws k r).sum = deep ws (k+1) := by
  induction r generalizing k with
  | zero =>
    have last : deep ws 12 = 0 := by
      rw [deep,List.countP_eq_zero]
      intro i mem
      have := ok.1.2 i mem
      simp only [decide_eq_true_eq]
      omega
    rw [show k = 10 by omega,trace,List.sum_nil,partition]
    have eq := children ok.1 (k := 10) (by decide)
    rw [show 10+1 = 11 by rfl] at eq ⊢
    rw [bottom ok] at eq
    rw [show 11+1 = 12 by rfl,last]
    omega
  | succ r ih =>
    have eq := ih (k := k+1) (by omega)
    have count := children ok.1 (k := k) (by omega)
    rw [trace,List.sum_cons,partition]
    omega

def active (ws : List Nat) := deep ws 1

theorem leaf_count {ws : List Nat} (ok : Full ws) :
    active ws = 2 + (profile ws).sum := (leaves ok (k := 0) (r := 10) rfl).symm

theorem eligible {ws : List Nat} (ok : Full ws) (b : Nat) :
    Legal 10 1 b (profile ws) ↔ active ws ≤ b+2 := by
  rw [leaf_count ok]
  have l := legal ok
  unfold Legal
  exact ⟨fun h => by omega,fun cap => ⟨l.1,l.2.1,by omega⟩⟩

theorem direct_language {book : Book} {data : Bytes} (wire : BookSpec book data) :
    active book.widths ≤ 129 ↔
      ∃ b : Book, Direct.Available b ∧
        ∀ bs, (b.alphabet.parse bs).isSome = (book.alphabet.parse bs).isSome := by
  rw [← eligible (from_book wire) 127]
  constructor
  · intro ok
    obtain ⟨b,valid,eq⟩ := Direct.reachable ok
    obtain ⟨_,other⟩ := Direct.wire valid
    exact ⟨b,valid,(same_language other wire).mpr eq⟩
  · rintro ⟨b,valid,obs⟩
    obtain ⟨_,other⟩ := Direct.wire valid
    rw [← (same_language other wire).mp obs]
    exact Direct.legal valid

namespace Slice.Packed

theorem sparse {flat : Wire.Narrow.Flat} {book : Book} {data : Bytes}
    (built : prepare 127 32 = some flat)
    (wire : BookSpec book data) (le : active book.widths ≤ 129) :
    useKey flat 127 3105072736 (key flat 127 32 book) = some (Validation.compile book) :=
  restore covers_direct built Series.direct_count (by decide) (from_book wire)
    ((eligible (from_book wire) 127).mpr le)

end Slice.Packed
end RCompress.PrefixCode.Threshold
