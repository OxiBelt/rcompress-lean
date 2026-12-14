import RCompress.Formats.Zstd.CountProfile
import RCompress.Formats.Zstd.Sizing

namespace RCompress.Zstd.Seq.Count
open Wire

def Long (p : Rule) (n : Nat) := n < 128 ∧ (0 < n ∨ p = Rule.numeric)

def wide (n : Nat) : Bytes := [128,UInt8.ofNat n]

variable {p : Rule} {n : Nat} {bs : Bytes}

theorem unitField {x : Nat} (lt : x < 256) : little 1 x = [UInt8.ofNat x] := by
  have eq : LEField 1 x [UInt8.ofNat x] := by
    simp [LEField,unpack_cons,UInt8.toNat_ofNat',Nat.mod_eq_of_lt lt]
  exact (leField_iff.mp eq).2.symm

theorem normal (ok : Spells p n bs) :
    n < 98048 ∧ (bs = writeAmount n ∨ Long p n ∧ bs = wide n) := by
  rcases ok with ok|⟨rfl,rfl,rfl⟩
  · cases ok with
    | small lt field =>
      obtain ⟨_,rfl⟩ := leField_iff.mp field
      exact ⟨by omega,Or.inl (by rw [writeAmount,ite_eq_left lt])⟩
    | @medium x y a b lo hi pos one two =>
      obtain ⟨_,rfl⟩ := leField_iff.mp one
      obtain ⟨cap,rfl⟩ := leField_iff.mp two
      change y < 256 at cap
      refine ⟨by omega,?_⟩
      by_cases short : (x-128)*256+y < 128
      · right
        refine ⟨⟨short,Or.inl pos⟩,?_⟩
        rw [unitField (by omega : x < 256),unitField cap,wide,
          show (x-128)*256+y = y by omega,show x = 128 by omega]
        rfl
      · left
        rw [writeAmount,ite_eq_right short,ite_eq_left (by omega),
          show 128+((x-128)*256+y)/256 = x by omega,
          show ((x-128)*256+y)%256 = y by omega]
    | @large y a b one two =>
      obtain ⟨_,rfl⟩ := leField_iff.mp one
      obtain ⟨cap,rfl⟩ := leField_iff.mp two
      refine ⟨by omega,Or.inl ?_⟩
      rw [writeAmount,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
  · exact ⟨by decide,Or.inr ⟨⟨by decide,Or.inr rfl⟩,rfl⟩⟩

theorem alias_iff : Spells p n bs ↔
    n < 98048 ∧ (bs = writeAmount n ∨ Long p n ∧ bs = wide n) := by
  refine ⟨normal,?_⟩
  rintro ⟨fit,rfl|⟨⟨lt,enabled⟩,rfl⟩⟩
  · exact Or.inl (amount_spec fit)
  · by_cases zero : n = 0
    · subst n
      exact Or.inr ⟨enabled.resolve_left (Nat.lt_irrefl _),rfl,rfl⟩
    · have h := Amount.medium (x := 128) (y := n) (by decide) (by decide) (by omega)
        (leField_iff.mpr ⟨by decide,rfl⟩) (leField_iff.mpr ⟨by omega,rfl⟩)
      rw [unitField (by decide : 128 < 256),unitField (by omega : n < 256),
        show (128-128)*256+n = n by omega] at h
      exact Or.inl h

theorem bounds (ok : Spells p n bs) :
    (writeAmount n).length ≤ bs.length ∧ bs.length ≤ (writeAmount n).length+1 := by
  rcases (normal ok).2 with rfl|⟨⟨lt,_⟩,rfl⟩
  · omega
  · rw [Quotient.amount_eq,Quotient.amount,ite_eq_left lt];simp [wide]

end RCompress.Zstd.Seq.Count
