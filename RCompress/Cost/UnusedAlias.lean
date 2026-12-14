import RCompress.Prefix.StrictSupport
import RCompress.Formats.Deflate.AliasLearned

namespace RCompress.Deflate.Variant.Learn
open LZ Wire PrefixCode RCompress.Deflate.Dynamic

variable {ts : List Token} {b : Books} {i j k : Nat}

theorem shrink (valid : Ready fixedLL fixedD ts) (active : Ready b.ll b.dd ts)
    (first : i ∈ Training.left ts) (second : j ∈ Training.left ts) (order : i < j)
    (none : k ∉ Training.left ts) (extra : 0 < PrefixCode.width b.literals k) :
    (body (Training.train ts).ll (Training.train ts).dd ts).length <
      (body b.ll b.dd ts).length := by
  obtain ⟨ll,dd⟩ := Training.active _ active
  have bound : (PM.active (weights ts)).length ≤ 2^15 :=
    Nat.le_trans (PM.active_bound _) (by rw [weights,histogram_size];exact Training.ll_room _)
  have two : 2 ≤ (PM.active (weights ts)).length :=
    PM.has_two order (by rw [value valid];exact List.count_pos_iff.mpr first)
      (by rw [value valid];exact List.count_pos_iff.mpr second)
  have cover : PM.Covers (weights ts) b.literals := by
    intro s pos
    rw [value valid] at pos
    exact ll _ (List.count_pos_iff.mp pos)
  have absent : PrefixCode.width (weights ts) k = 0 := by
    rw [value valid];exact List.count_eq_zero.mpr none
  have lower := PM.strict_sparse (by decide : 0 < 15) bound two b.left cover absent extra
  have low : charge ts < PrefixCode.bill b.literals (Training.left ts) := by
    rw [← trainPrice_eq valid,← histogram_price _ (within valid)]
    exact lower
  obtain ⟨_,path⟩ := witness valid (List.replicate 32768 0)
    (by rw [List.length_replicate];exact Nat.le_refl _)
  have right := PrefixCode.optimal (by decide : 0 < 15) (Training.dd_room ts)
    (Training.extent_live (Training.right_range path)) b.right dd
  rw [Training.body_price,Training.body_price]
  exact Nat.add_lt_add_right (Nat.add_lt_add_of_lt_of_le low right) _

theorem edge (valid : Ready fixedLL fixedD ts) (present : 0 < count258 ts) :
    284 ∈ Training.left (sample true ts) ∧ 285 ∉ Training.left (sample true ts) := by
  rw [events valid,← List.count_pos_iff,freq (by decide : 284 < 285),count valid,
    ite_eq_left rfl]
  exact ⟨by omega,by simp [merge];grind⟩

end RCompress.Deflate.Variant.Learn
