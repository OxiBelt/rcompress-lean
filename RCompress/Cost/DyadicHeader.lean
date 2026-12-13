import RCompress.Formats.Zstd.Huffman.Dyadic

namespace RCompress.Zstd.Huffman.Dyadic
open FSE Wire PrefixCode

theorem field (n x : Nat) (cap : n ≤ 32) (small : x ≤ 17) :
    (putBound (n+1) x).length ≤ 5 := by
  by_cases lo : n+1 < 32
  · have le : (n+1).log2 < 5 := (Nat.log2_lt (by omega)).mpr lo
    rw [putBound]
    split
    · rw [low_length];omega
    split <;> simp <;> omega
  · have range : n = 31 ∨ n = 32 := by omega
    rcases range with rfl|rfl
    · have enough : x < cutoff (31+1) := by change x < 31;omega
      rw [putBound,ite_eq_left enough,low_length];decide
    · have enough : x < cutoff (32+1) := by change x < 30;omega
      rw [putBound,ite_eq_left enough,low_length];decide

theorem counts (ls : List Nat) (active : ∀ k ∈ ls, 0 < k) (n : Nat) (cap : n ≤ 32) :
    (putCounts n (distribution ls)).length ≤ 5*ls.length := by
  induction ls generalizing n with
  | nil => rw [distribution,List.map_nil,putCounts];simp
  | cons k ks ih =>
    obtain ⟨pos,tail⟩ := List.forall_mem_cons.mp active
    let mass := 2^(5-k)
    have big : 0 < mass := Nat.two_pow_pos _
    have small : mass ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5-k ≤ 4)
    have live : (Int.ofNat mass) ≠ 0 := by
      intro eq
      exact Nat.ne_of_gt big (congrArg Int.natAbs eq)
    have limit := field n (Int.ofNat mass+1).toNat cap (by
      change (↑mass+1 : Int).toNat ≤ 17;omega)
    have rest := ih tail (n-mass) (by omega)
    change (putCounts n (Int.ofNat mass :: distribution ks)).length ≤ _
    rw [putCounts,ite_eq_right live,List.length_append,List.length_cons]
    exact Nat.le_trans (Nat.add_le_add limit rest) (by omega)

theorem header {ls : List Nat} (ok : Full ls) : (describe ls).bytes.length ≤ 8 := by
  have le := counts ls (fun _ mem => (ok.active _ mem).1) (2^5) (by decide)
  rw [ok.size] at le
  rw [Description.bytes,pack_length,List.length_append,low_length]
  change (4+(putCounts (2^5) (distribution ls)).length+7)/8 ≤ 8
  omega

end RCompress.Zstd.Huffman.Dyadic
