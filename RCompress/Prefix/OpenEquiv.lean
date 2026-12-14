import RCompress.Prefix.OpenWitness

namespace RCompress.PrefixCode.Threshold
open Wire Zstd.Huffman

def Indistinguishable (ws ys : List Nat) :=
  ∀ bs, (next (row ws) bs).isSome = (next (row ys) bs).isSome

theorem row_profile (ws : List Nat) : row ws = ((profile ws).map Nat.toUInt8).toArray := by
  simp [row,trace_profile,levels,Function.comp_def]

theorem classify {ws ys : List Nat} (a : Full ws) (b : Full ys) :
    Indistinguishable ws ys ↔ profile ws = profile ys := by
  constructor
  · intro eq
    rw [trace_profile,trace_profile]
    apply List.map_congr_left
    intro k hit
    have le : k ≤ 11 := by
      obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hit
      have := List.mem_range.mp mem
      omega
    exact Nat.le_antisymm (ordered b a (fun bs => (eq bs).symm) le) (ordered a b eq le)
  · intro eq bs
    rw [row_profile,eq,← row_profile]

theorem represented {xs : List Nat} :
    Legal 10 1 254 xs ↔ ∃ book : Book, ∃ data, BookSpec book data ∧ profile book.widths = xs := by
  constructor
  · intro ok
    obtain ⟨book,data,wire,_,eq⟩ := reachable ok
    exact ⟨book,data,wire,eq⟩
  · rintro ⟨book,data,wire,rfl⟩
    exact legal (from_book wire)

/-- Actual tree-reader accept/reject observations suffice. -/
theorem same_language {a b : Book} {da db : Bytes} (va : BookSpec a da) (vb : BookSpec b db) :
    (∀ bs, (a.alphabet.parse bs).isSome = (b.alphabet.parse bs).isSome) ↔
      profile a.widths = profile b.widths := by
  rw [← classify (from_book va) (from_book vb)]
  unfold Indistinguishable
  simp only [book_eq (from_book va),book_eq (from_book vb),Option.isSome_map]

end RCompress.PrefixCode.Threshold
