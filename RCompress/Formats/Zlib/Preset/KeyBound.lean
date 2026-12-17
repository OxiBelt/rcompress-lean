import RCompress.Formats.Zlib.Preset.ProjectedKeys

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

theorem seedLE (ts : List Token) : (Credit.bill ts).seed ≤ (Credit.bill ts).reach := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [Credit.cons]
    cases t <;> simp only [Credit.thenDo,Credit.single] <;> omega

/-- The projected key cannot carry more independent octets than the entire output. -/
theorem information {p : Limits} {h y : Bytes} {ts : List Token} (ok : Expands p h ts y) :
    (Credit.indices ts).length ≤ y.length := by
  let cap := 2^(8*y.length)
  let save := fun a : Bytes => Wire.value (Wire.unpack ((LZ.decode p a ts).getD [])) % cap
  have bound (a : Bytes) (_ : a.length = (Credit.bill ts).seed) : save a < cap :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have reconstruct (a : Bytes) (_ : a.length = (Credit.bill ts).seed) (z : Bytes)
      (run : Expands p a ts z) : some (little y.length (save a)) = some z := by
    have len := (Credit.count ok).symm.trans (Credit.count run)
    have sz : (Wire.unpack z).length = 8*y.length := by rw [unpack_length,len]
    have fits : Wire.value (Wire.unpack z) < cap := by
      unfold cap
      rw [←sz]
      exact value_bound _
    apply congrArg some
    unfold save
    rw [LZ.decode_iff.mpr run,Option.getD_some,Nat.mod_eq_of_lt fits]
    apply unpack_injective
    rw [unpack_little,←sz,low_value]
  have le := Credit.minimum ok save (fun i => some (little y.length i)) cap bound reconstruct
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
  rw [Credit.bits] at h
  omega

theorem bound {t : Task} {w k : Nat} {d y : Bytes} (ok : t.Admits w k d y) :
    (key t d).length ≤ min (min w 32768) k ∧
    (key t d).length ≤ min d.length y.length := by
  have source := (Credit.possible.mp ⟨_,ok.1⟩).2
  have src := seedLE t.tokens
  have count := Credit.space t.tokens
  have data := information ok.1
  have length := ok.2.1
  simp only [Fused.policy] at source
  rw [key,Credit.pack_size]
  omega

end Project

end Catalogue

end RCompress.Zlib.Preset
