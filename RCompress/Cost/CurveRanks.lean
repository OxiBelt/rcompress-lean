import RCompress.Cost.CurveEnvelope
import RCompress.Core.Numbering

namespace RCompress.Deflate.Describe.Number.Cache

attribute [local irreducible] Stair.Bands.offset

theorem recovers {v : Nat} (low : v < count) :
    (recover v).Fits ∧ (recover v).index = v := by
  have cold : v%2228 < 2228 := Nat.mod_lt _ (by decide)
  have hot : v/2228 < Stair.Bands.offset 27 + 1 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2228)).mpr low
  have small {n : Nat} (lt : n < 2228) : ∀ a, optionValue n = some a → a ≤ 2226 := by
    cases n with
    | zero => intro a h;cases h
    | succ n =>
      intro a hit
      have := Option.some.inj hit
      omega
  have inv : (∀ v', (optionValue (v/2228)).map unpackSeries = some v' → v'.Fits) ∧
      optionCode (((optionValue (v/2228)).map unpackSeries).map Series.index) = v/2228 := by
    generalize v/2228 = i at hot ⊢
    cases i with
    | zero => exact ⟨(by intro u h;cases h),rfl⟩
    | succ j =>
      have ok := recover_series (Nat.lt_of_succ_lt_succ hot)
      simp only [optionValue,Option.map_some,Option.some.injEq,optionCode,Option.getD_some,ok.2]
      exact ⟨by rintro _ rfl;exact ok.1,trivial⟩
  refine ⟨⟨small cold,inv.1⟩,?_⟩
  rw [Summary.index,recover]
  dsimp only
  rw [option_inv,inv.2,Nat.mod_add_div]

abbrev Index := {v : Summary // v.Fits}

def numbering : Numbering Index where
  count := count
  positive := Nat.lt_trans (Nat.two_pow_pos _) size.2.1
  rank v := v.val.index
  unrank i := if h : i < count then ⟨recover i,(recovers h).1⟩ else
    ⟨⟨none,none⟩,by constructor <;> intro x e <;> contradiction⟩
  bound v := bound v.property
  decode v := by
    simp only [dite_eq_left (bound v.property),back v.property]
  encode i h := by
    rw [dite_eq_left h]
    exact (recovers h).2

theorem lower_bank (encode : Index → Nat)
    (exact : ∀ a b, encode a = encode b → a = b)
    (small : ∀ x, encode x < 2^39) : False :=
  Nat.not_le_of_gt size.2.1 (numbering.minimum encode exact _ small)

def pack (f : Curve) := BitVec.ofNat 40 (summarize f).index

def lookup40 (b : BitVec 40) := (recover b.toNat).atPrice

theorem correct {f : Curve} (legal : Limit f) {i : Nat} (small : i ≤ 7) :
    lookup40 (pack f) i = f i := by
  have ok := valid legal
  have low := Nat.lt_of_lt_of_le (bound ok) size.2.2
  rw [lookup40,pack,BitVec.toNat_ofNat,Nat.mod_eq_of_lt low,back ok]
  exact roundtrip legal small

end RCompress.Deflate.Describe.Number.Cache
