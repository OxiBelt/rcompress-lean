import RCompress.Formats.Zstd.Templates.Schedule.StreamBuilder
import RCompress.Formats.Zstd.Templates.Schedule.LookaheadWitness

namespace RCompress.Zstd.Templates.Schedule
open Huffman

/-- The pipeline variants must accept exactly the same byte representation. -/
theorem interchange (n : Nat) (xs : Bytes) (k : Nat) :
    ∀ rule, Zstd.decode (Group.profile rule) k (encode n xs) =
      if xs.length ≤ k then some xs else none := by
  intro rule
  rw [← decode_eq,codec]

def spike (a : Origin) : Bytes :=
  List.replicate (2*charge none a + 9) (UInt8.ofNat a.val) ++ [UInt8.ofNat (a.val+15)]

theorem extremes (a b : Origin) : Pairs.Valid b (spike a) ↔ a = b := by
  have lo : (UInt8.ofNat a.val).toNat = a.val := by
    exact UInt8.toNat_ofNat_of_lt (show a.val < 256 by omega)
  have hi : (UInt8.ofNat (a.val+15)).toNat = a.val+15 := by
    exact UInt8.toNat_ofNat_of_lt (show a.val+15 < 256 by omega)
  constructor
  · intro ok
    have l := ok (UInt8.ofNat a.val) (by simp [spike])
    have h := ok (UInt8.ofNat (a.val+15)) (by simp [spike])
    unfold Pairs.Inside at l h
    rw [lo] at l
    rw [hi] at h
    exact Fin.ext (by omega)
  · rintro rfl y hit
    simp only [spike,List.mem_append,List.mem_replicate,List.mem_singleton] at hit
    rcases hit with ⟨_,rfl⟩|rfl <;> unfold Pairs.Inside <;> omega

end RCompress.Zstd.Templates.Schedule
