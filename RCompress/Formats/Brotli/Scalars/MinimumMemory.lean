import RCompress.Formats.Brotli.Scalars.FixedCheckpoint

namespace RCompress.Brotli.Scalars

namespace Mask

variable {n : Nat} {save : Bytes → Bytes → Fin n} {finish : Fin n → Bytes → Bytes → Bool}

theorem separate (works : Works save finish) (a b : Mask)
    (merged : save a.input a.target = save b.input b.target) : a = b := by
  apply ext
  intro q
  have probe (m : Mask) :
      finish (save m.input m.target) (only q).before (only q).after ↔ m.Allows q :=
    (works _ _ (leftPrefix m) (fourBytes m).1 (fourBytes m).2 _ _ rfl rfl).trans
      (suffixTest m q)
  rw [← probe a,merged,probe b]

theorem minimum (works : Works save finish) : 67714 ≤ n := by
  let f : Code → Fin n := fun i => save (unpack i).input (unpack i).target
  have inj : Function.Injective f := by
    intro i j eq
    have masks := separate works (unpack i) (unpack j) eq
    rw [← decodeEncode i,← decodeEncode j,masks]
  have nodup : ((List.finRange 67714).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange 67714).imp
      (fun rel eq => rel (inj eq)))
  have subset : ((List.finRange 67714).map f) ⊆ List.finRange n := fun _ _ => List.mem_finRange _
  have lim := nodup.length_le_of_subset subset
  simpa using lim

theorem minimumBits {b : Nat} {save : Bytes → Bytes → Fin (2^b)}
    {finish : Fin (2^b) → Bytes → Bytes → Bool} (works : Works save finish) : 17 ≤ b := by
  have low := minimum works
  by_cases le : b ≤ 16
  · have bad := Nat.pow_le_pow_right (by decide : 0 < 2) le
    omega
  omega

end Mask

end RCompress.Brotli.Scalars
