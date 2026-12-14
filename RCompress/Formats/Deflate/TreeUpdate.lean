import RCompress.Prefix.ReplaceUnit
import RCompress.Cost.AliasFee

namespace RCompress.Deflate.Variant.Donor
open PrefixCode RCompress.Deflate.Dynamic

def Base (b : Books) :=
  CountsOK b ∧ Legal .complete b.literals b.distances ∧
    ordinary b = 0 ∧ 0 < extension b

def source (b : Books) := b.literals.take 285

variable {b : Books}

theorem size (ok : Base b) : (source b).length = 285 := by
  have cap := width_pos ok.2.2.2
  exact List.length_take_of_le cap

theorem at_old (b : Books) {i : Nat} (lt : i < 285) :
    width (source b) i = width b.literals i := by
  simp [source,width,lt]

theorem positive_alphabet (ok : Base b) : used b.literals 15 = 2^15 := by
  rcases ok.2.1.2.1 with impossible|full|⟨little,single⟩
  · contradiction
  · exact full
  · have one {i : Nat} (present : 0 < width b.literals i) : b.literals[i]? = some 1 := by
      have idx := (width_spec present).1
      have le := of_decide_eq_true (List.all_eq_true.mp little _ (List.mem_of_getElem? idx))
      rw [idx,show width b.literals i = 1 by omega]
    have l : 0 < (b.literals.take 284).count 1 :=
      List.count_pos_iff.mpr (List.mem_of_getElem? (i := 256) (by
        rw [List.getElem?_take,ite_eq_left (by decide : 256 < 284)];exact one ok.2.1.1))
    have r : 0 < (b.literals.drop 284).count 1 :=
      List.count_pos_iff.mpr (List.mem_of_getElem? (i := 0) (by
        rw [List.getElem?_drop,Nat.add_zero];exact one ok.2.2.2))
    have add := List.count_append (a := 1) (l₁ := b.literals.take 284) (l₂ := b.literals.drop 284)
    rw [List.take_append_drop] at add
    omega

theorem small (b : Books) : ∀ n ∈ source b, n ≤ 15 :=
  fun n mem => b.left.2 n (List.mem_of_mem_take mem)

theorem budget (ok : Base b) : used (source b) 15 = 2^15 := by
  have hi := ok.1.2.1
  have orig := positive_alphabet ok
  by_cases exactLen : b.literals.length ≤ 285
  · rw [source,List.take_of_length_le exactLen,orig]
  · have lt : 285 < b.literals.length := by omega
    have eq : b.literals = source b ++ [0] := by
      have old : b.literals[285] = 0 := by
        simpa [ordinary,PrefixCode.width,List.getElem?_eq_getElem lt] using ok.2.2.1
      have last := List.take_succ_eq_append_getElem lt
      rw [List.take_of_length_le (by omega : b.literals.length ≤ 285+1),old] at last
      exact last
    rw [← mass_sum b.left.2,eq,List.map_append,List.sum_append,mass_sum (small b)] at orig
    simpa [scaledUnit] using orig

end RCompress.Deflate.Variant.Donor
