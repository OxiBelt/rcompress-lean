import RCompress.Formats.Deflate.VariantShell
import RCompress.Formats.Zlib

namespace RCompress.Deflate.Variant
open Wire

def zlib (d : Option Bytes) : Shell where
  opening xs := do
    let (h,r) ← Zlib.Header.read xs
    let (history,tail) ← Zlib.readSeed d h.preset r
    return (⟨h.window,history⟩,tail)
  head a bs := ∃ h : Zlib.Header, ∃ seed, h.Valid ∧ Zlib.Seed d h.preset a.history seed ∧
    a.window = h.window ∧ bs = h.bytes++seed
  ending out := big 4 (Adler.checksum out)
  trailer out bs := BEField 4 (Adler.digest out) bs
  starts := by
    rintro xs ⟨w,history⟩ tail
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Zlib.Header.read_iff,
      Zlib.seed_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨h,_,⟨ok,rfl⟩,_,_,⟨seed,found,rfl⟩,eq,rfl⟩
      cases eq
      exact ⟨_,⟨h,seed,ok,found,rfl,rfl⟩,(List.append_assoc ..).symm⟩
    · rintro ⟨_,⟨h,seed,ok,found,rfl,rfl⟩,rfl⟩
      exact ⟨_,_,⟨ok,List.append_assoc ..⟩,_,_,⟨_,found,rfl⟩,rfl,rfl⟩
  ends := by
    intro out bs
    have fit : Adler.digest out < 2^(8*4) := Adler.digest_bound _
    rw [beField_iff,Adler.checksum_eq,and_iff_right fit]

variable {out xs tail : Bytes} {k : Nat} {d : Option Bytes}

theorem zlib_base : (zlib d).Word (Stream .complete) out xs ↔ Zlib.Stream d out xs := by
  constructor
  · intro ok
    cases ok with
    | @data a x body y head payload trailer =>
      obtain ⟨h,_,valid,found,w,rfl⟩ := head
      rw [w] at payload
      exact .data valid found payload trailer
  · intro ok
    cases ok with
    | @data h seed history payload sum valid found raw checksum =>
      exact .data (a := ⟨h.window,history⟩) ⟨h,_,valid,found,rfl,rfl⟩ raw checksum

theorem preset (got : Zlib.read d k xs = some (out,tail)) :
    (zlib d).check k xs = some (out,tail) := by
  obtain ⟨le,_,ok,rfl⟩ := Zlib.read_iff.mp got
  exact Shell.exact.mpr ⟨le,_,Shell.included (zlib_base.mpr ok),rfl⟩

end RCompress.Deflate.Variant
