import RCompress.Core.Varint

namespace RCompress.Wire.Varint.Tiny

def low (x : Nat) := UInt8.ofNat x
def high (x : Nat) := UInt8.ofNat (128+x)

variable {x k : Nat} {xs : Bytes}

theorem low_value (small : x < 128) : (low x).toNat = x := by
  rw [low,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]

theorem high_value (small : x < 128) : (high x).toNat = 128+x := by
  rw [high,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]

theorem zero_iff : Spells 0 xs ↔ ∃ n, xs = List.replicate n 128 ++ [0] := by
  constructor
  · intro ok
    generalize eq : 0 = x at ok
    induction ok with
    | stop b small =>
      have eqv := congrArg UInt8.ofNat eq
      rw [UInt8.ofNat_toNat] at eqv
      exact ⟨0,by rw [← eqv];rfl⟩
    | @more v bs b ge more ih =>
      obtain ⟨m,rfl⟩ := ih (by omega)
      have eqv : b = 128 := by
        exact (UInt8.ofNat_toNat (x := b)).symm.trans (congrArg UInt8.ofNat (show b.toNat = 128 by omega))
      exact ⟨m+1,by rw [List.replicate_succ,eqv];rfl⟩
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact .stop 0 (by decide)
    | succ n ih =>
      rw [List.replicate_succ]
      exact .more 128 (by decide) ih

theorem types (small : x < 128) :
    Spells x xs ↔ xs = [low x] ∨
      ∃ n, xs = high x::(List.replicate n 128 ++ [0]) := by
  constructor
  · intro ok
    cases ok with
    | stop b => left;rw [low,UInt8.ofNat_toNat]
    | @more v bs b ge more =>
      have zero : v = 0 := by omega
      subst v
      obtain ⟨n,rfl⟩ := zero_iff.mp more
      have eq : high (b.toNat-128+128*0) = b := by
        rw [high,show 128+(b.toNat-128+128*0) = b.toNat by omega,UInt8.ofNat_toNat]
      exact Or.inr ⟨n,by rw [eq]⟩
  · rintro (rfl|⟨n,rfl⟩)
    · have h := Spells.stop (low x) (by rw [low_value small];exact small)
      rwa [low_value small] at h
    · have h := Spells.more (high x) (by rw [high_value small];omega)
        (zero_iff.mpr ⟨n,rfl⟩)
      rwa [high_value small,Nat.add_sub_cancel_left,Nat.mul_zero,Nat.add_zero] at h

end RCompress.Wire.Varint.Tiny
