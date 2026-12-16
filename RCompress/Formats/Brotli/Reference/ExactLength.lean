import RCompress.Formats.Brotli.Reference.SharedStream

namespace RCompress.Brotli.Singleton
open Wire Encode

open Shared

def lengthFee (n : Nat) := if n < 10 then 0 else if n < 14 then 1 else if n < 22 then 2 else 3

theorem lengths {n : Nat} (lo : 4 ≤ n) (hi : n ≤ 31) :
    (tailOf (One.q n)).length = lengthFee n := by
  have all : ∀ i : Fin 32, 4 ≤ i.val → (tailOf (One.q i.val)).length = lengthFee i.val := by
    decide +kernel
  exact all ⟨n,Nat.lt_succ_of_le hi⟩ lo

def bits (n d : Nat) := 63+lengthFee n+(choose d).price
def bytePrice (n d : Nat) := (bits n d+7)/8

theorem raw (c : Choice) {n m : Nat} (lo : 4 ≤ n) (hi : n ≤ 31)
    (out : m ≤ 541) : (c.raw n m).length = 63+lengthFee n+c.price := by
  have h := charged c n
  have final : (Uniform.finalHeader m).length = 20 := by
    simp [Uniform.finalHeader,Uniform.extra,show m ≤ 65536 by omega,low_length]
  simp only [Choice.raw,Choice.payload,Choice.data,List.length_append,lengths lo hi,final]
  omega

theorem price (c : Choice) {n m : Nat} (lo : 4 ≤ n) (hi : n ≤ 31)
    (out : m ≤ 541) : (c.write n m).length = (63+lengthFee n+c.price+7)/8 := by
  rw [Choice.write,pack_length,raw c lo hi out]

theorem atMost {d : Nat} (lo : 0 < d) (hi : d ≤ wideMax) (n : Nat) :
    bytePrice n d ≤ 19 ∧ (d ≤ ordinaryMax → bytePrice n d ≤ 13) := by
  have e : lengthFee n ≤ 3 := by unfold lengthFee;repeat' first | omega | split
  have := resource lo hi
  unfold bytePrice bits
  omega

theorem language (n : Nat) {d e : Nat} (low : 0 < d) (le : d ≤ e) (hi : e ≤ wideMax) :
    bits n d ≤ bits n e ∧ bytePrice n d ≤ bytePrice n e := by
  have := monotonePrice low le hi
  unfold bytePrice bits;omega

end RCompress.Brotli.Singleton
