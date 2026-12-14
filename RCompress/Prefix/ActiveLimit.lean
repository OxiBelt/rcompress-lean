import RCompress.Prefix.ActiveBook
import RCompress.Cost.ExactPayload

namespace RCompress.PrefixCode.Threshold
open Enumerate Zstd.Huffman

/- Counts for 137, 138, and 139 active leaves. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem neighbors :
    count 10 1 135 = 4091348697 ∧ count 10 1 136 = 4227706737 ∧
    count 10 1 137 = 4367054455 := by
  rw [← Series.coefficient (by decide : 10 ≤ 10) (by decide : 135 ≤ 254),
    ← Series.coefficient (by decide : 10 ≤ 10) (by decide : 136 ≤ 254),
    ← Series.coefficient (by decide : 10 ≤ 10) (by decide : 137 ≤ 254)]
  decide +kernel

theorem maximum {n : Nat} :
    count 10 1 (n-2) ≤ 2^32 ↔ n ≤ 138 := by
  constructor
  · intro cap
    by_cases le : n ≤ 138
    · exact le
    · have h := Slice.Packed.mono_count (show 137 ≤ n-2 by omega) 10 1
      rw [neighbors.2.2] at h
      omega
  · intro le
    have h := Slice.Packed.mono_count (show n-2 ≤ 136 by omega) 10 1
    rw [neighbors.2.1] at h
    omega

/-- Any successful four-byte key for all books of up to n active
    symbols forces this limit, regardless of the representation. -/
theorem necessary {n : Nat} (store : Book → UInt32)
    (preserved : ∀ a b da db, BookSpec a da → BookSpec b db →
      active a.widths ≤ n → active b.widths ≤ n → store a = store b →
      ∀ bs, (a.alphabet.parse bs).isSome = (b.alphabet.parse bs).isSome) :
    n ≤ 138 := by
  by_cases le : n ≤ 138
  · exact le
  have represent (x : Signatures 137) :
      ∃ b : Book, ∃ data, BookSpec b data ∧ profile b.widths = x.val ∧ active b.widths ≤ n := by
    have legal := x.property
    obtain ⟨b,data,wire,eq⟩ := (represented (xs := x.val)).mp
      ⟨legal.1,legal.2.1,Nat.le_trans legal.2.2 (by decide)⟩
    exact ⟨b,data,wire,eq,by rw [leaf_count (from_book wire),eq]; have := legal.2.2; omega⟩
  let rep := fun x : Signatures 137 => (represent x).choose
  have injective : ∀ x y : Signatures 137, (store (rep x)).toNat = (store (rep y)).toNat →
      x = y := by
    intro x y same
    obtain ⟨_,vx,hx,sx⟩ := (represent x).choose_spec
    obtain ⟨_,vy,hy,sy⟩ := (represent y).choose_spec
    have obs := preserved _ _ _ _ vx vy sx sy (UInt32.toNat_inj.mp same)
    exact Subtype.ext (hx.symm.trans (((same_language vx vy).mp obs).trans hy))
  have need : 4367054455 ≤ 2^32 :=
    (numbers 137 4367054455 (by decide) neighbors.2.2).minimum _
      injective _ (fun x => (store (rep x)).toNat_lt)
  omega

end RCompress.PrefixCode.Threshold
