import RCompress.Formats.Zstd.CountNormalize

namespace RCompress.Zstd.Seq.Count
open Wire

def Allows (p : Rule) (old : Option Tables) (qs : List Sequence)
    (new : Option Tables) (bs : Bytes) :=
  Section old qs new bs ∨
    (p = Rule.numeric ∧ bs = [128,0] ∧ qs = [] ∧ new = old)

def interpret (p : Rule) (old : Option Tables) (bs : Bytes) :=
  if p = Rule.numeric ∧ bs = [128,0] then some ([],old) else readSection old bs

variable {p : Rule} {old new : Option Tables} {qs : List Sequence} {xs : Bytes}

theorem section_iff : interpret p old xs = some (qs,new) ↔ Allows p old qs new xs := by
  rw [interpret,Allows,← section_exact]
  split
  next yes =>
    obtain ⟨rfl,rfl⟩ := yes
    simp [readSection,excluded,eq_comm]
  next no => grind

theorem unchanged (old : Option Tables) (xs : Bytes) :
    interpret .firstByte old xs = readSection old xs := by simp [interpret]

theorem preserve_section (p : Rule) (old : Option Tables) (xs : Bytes) :
    readSection old (shrink p xs) = interpret p old xs := by
  rw [readSection,preserve,interpret,readSection]
  by_cases short : ∃ ys, xs = 128::0::ys
  · obtain ⟨ys,rfl⟩ := short
    cases p <;> cases ys <;> simp [read,excluded]
  · have eq : read p xs = readAmount xs := by
      unfold read
      split
      next ys => exact False.elim (short ⟨ys,rfl⟩)
      next => rfl
    have ne : xs ≠ [128,0] := fun h => short ⟨[],h⟩
    rw [eq,ite_eq_right (fun h => ne h.2)]

theorem transported :
    Section old qs new (shrink p xs) ↔ Allows p old qs new xs := by
  rw [← section_exact,preserve_section,section_iff]

theorem minimum {n : Nat} {front tail : Bytes} {q : Rule}
    (hit : read p xs = some (n,tail)) (alt : Spells q n front) :
    (shrink p xs).length ≤ (front++tail).length := by
  rw [rewrite hit,List.length_append,List.length_append]
  exact Nat.add_le_add_right (bounds alt).1 _

end RCompress.Zstd.Seq.Count
