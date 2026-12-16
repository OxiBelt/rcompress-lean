import RCompress.Formats.Zstd.Huffman.Pairs.RelativeCodes

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

def pair (x y : Nat) := UInt8.ofNat (x+16*y)
def lo (u : UInt8) := u.toNat%16
def hi (u : UInt8) := u.toNat/16

theorem bounds (u : UInt8) : lo u < 16 ∧ hi u < 16 := by
  have := u.toNat_lt
  unfold lo hi
  omega

theorem join (u : UInt8) : pair (lo u) (hi u) = u := by
  rw [pair,lo,hi,Nat.mod_add_div,UInt8.ofNat_toNat]

theorem split {x y : Nat} (p : x < 16) (q : y < 16) :
    lo (pair x y) = x ∧ hi (pair x y) = y := by
  rw [lo,hi,pair,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (show x+16*y < 2^8 by omega)]
  omega

theorem octets {x y : Nat} (p : x < 16) (q : y < 16) :
    octet (pair x y) = (high 4 x).reverse ++ (high 4 y).reverse := by
  have h : ∀ i j : Fin 16, octet (pair i.val j.val) =
      (high 4 i.val).reverse ++ (high 4 j.val).reverse := by decide +kernel
  exact h ⟨x,p⟩ ⟨y,q⟩

theorem emit {x y : Nat} (p : x < 16) (q : y < 16) (bs : Bits) :
    pack ((high 4 x).reverse ++ ((high 4 y).reverse ++ bs)) = pair x y :: pack bs := by
  rw [← List.append_assoc,← octets p q]
  exact pack_append [pair x y] bs

theorem marker : pack [true] = [1] := by
  apply unpack_injective
  rw [unpack_pack]
  decide +kernel

theorem half {x : Nat} (p : x < 16) :
    pack ((high 4 x).reverse ++ [true]) = [pair x 1] := by
  have all : ∀ i : Fin 16, align ((high 4 i.val).reverse ++ [true]) =
      unpack [pair i.val 1] := by decide +kernel
  apply unpack_injective
  rw [unpack_pack]
  exact all ⟨x,p⟩

end RCompress.Zstd.Huffman.Pairs
