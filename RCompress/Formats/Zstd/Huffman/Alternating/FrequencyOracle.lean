import RCompress.Formats.Zstd.Huffman.Alternating.SearchCardinality

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

def frequency (log k : Nat) :=
  (tables (2^log) k).map (fun ps => Method.normalized ⟨log,ps⟩)

def menu (k : Nat) := Method.plain :: (frequency 5 k ++ frequency 6 k)

variable {d : Description} {k : Nat} {ws : List Nat} {raw : Bytes}

theorem contains (valid : d.Valid 6 12) (bound : d.weights.length ≤ k) :
    Method.normalized d ∈ menu k := by
  have lo := valid.1
  have hi := valid.2.2.1
  have found : Method.normalized d ∈ frequency d.log k :=
    List.mem_map.mpr ⟨d.weights,allTables.mpr ⟨valid.2.2.2.2.2,bound⟩,rfl⟩
  apply List.mem_cons_of_mem
  apply List.mem_append.mpr
  by_cases five : d.log = 5
  · exact .inl (by rwa [five] at found)
  · exact .inr (by rwa [show d.log = 6 by omega] at found)

theorem bounded (h : Method.normalized d ∈ menu k) : d.weights.length ≤ k := by
  simp only [menu,List.mem_cons,List.mem_append,frequency,List.mem_map,
    Method.normalized.injEq,reduceCtorEq,false_or] at h
  rcases h with ⟨ps,mem,e⟩|⟨ps,mem,e⟩ <;> subst d <;> exact (allTables.mp mem).2

def Candidate (k : Nat) (ws : List Nat) (raw : Bytes) :=
  Direct ws raw ∨ ∃ d : Description, d.weights.length ≤ k ∧ Form d ws raw

theorem exhaustive : Rival (menu k) ws raw ↔ Candidate k ws raw := by
  constructor
  · rintro ⟨p,mem,h⟩
    cases p with
    | plain => exact .inl h
    | normalized d => exact .inr ⟨d,bounded mem,h⟩
  · rintro (direct|⟨d,small,ok⟩)
    · exact ⟨.plain,List.mem_cons_self,direct⟩
    · exact ⟨_,contains (eligible ok).1 small,ok⟩

theorem sizeMenu (k : Nat) :
    (menu k).length = 1+((tables 32 k).length+(tables 64 k).length) := by
  simp only [menu,frequency,List.length_append,List.length_map,List.length_cons]
  rw [Nat.add_comm]

end RCompress.Zstd.Huffman.Alternating
