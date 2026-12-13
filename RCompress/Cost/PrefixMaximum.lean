import RCompress.Cost.LengthMaximum
import RCompress.Formats.Brotli.BoundComplex
import RCompress.Pipeline.InsertPack

namespace RCompress.Brotli.Limit
open Wire Run

def allowance (n : Nat) := 72+5*n

variable {n k : Nat} {xs rest : Bits} {c : Code}

theorem brief (small : n ≤ 2048) (read : (simple n).run xs = some (c,rest)) :
    xs.length ≤ 47+rest.length := by
  have size : alphabetBits n ≤ 11 := by
    rw [alphabetBits];split
    · decide
    next large =>
      have lg := (Nat.log2_lt (by omega : n-1 ≠ 0)).mpr (show n-1 < 2^11 by omega)
      omega
  rw [simple,Grammar.run_bind,Grammar.run_field] at read
  obtain ⟨⟨i,r⟩,head,more⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨le,rfl⟩ := readLow_iff.mp head
  dsimp only at more
  rw [Grammar.run_bind] at more
  obtain ⟨⟨ids,y⟩,array,finish⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨len,_,rfl⟩ := readFields_iff.mp array
  have cap : (putFields (alphabetBits n) ids).length ≤ 44 := by
    rw [putFields_len]
    exact Nat.le_trans (Nat.mul_le_mul (by omega : ids.length ≤ 4) size) (Nat.le_refl 44)
  rw [List.length_append,List.length_append,low_length]
  dsimp only at finish
  split at finish
  · cases y with
    | nil => contradiction
    | cons a data =>
      rw [Grammar.run_bind,Grammar.run_bit,Option.bind_some] at finish
      obtain ⟨_,rfl⟩ := require finish
      rw [List.length_cons];omega
  · rw [Grammar.run_bind,Grammar.run_pure,Option.bind_some] at finish
    obtain ⟨_,rfl⟩ := require finish;omega

theorem bounded (small : n ≤ 2048) (subset : k ≤ n) (yes : 0 < k)
    (read : (prefixCode n).run xs = some (c,rest)) (limited : c.Limited k) :
    xs.length ≤ allowance k + rest.length := by
  rw [prefixCode,Grammar.run_bind,Grammar.run_field] at read
  obtain ⟨⟨i,data⟩,mode,more⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨le,rfl⟩ := readLow_iff.mp mode
  dsimp only at more
  rw [List.length_append,low_length,allowance]
  split at more
  · have := brief small more;omega
  · have short := (Bounded.reduced subset).mpr ⟨more,limited⟩
    have := (aux yes short (by omega)).1
    omega

theorem unrestricted (small : n ≤ 2048) (yes : 0 < n)
    (read : (prefixCode n).run xs = some (c,rest)) :
    xs.length ≤ allowance n + rest.length ∧ Short c 15 :=
  ⟨bounded small (Nat.le_refl n) yes read (prefix_limited read),by
    obtain ⟨_,ok,_⟩ := (Grammar.run_iff ..).mp read
    exact Write.max_width ok⟩

end RCompress.Brotli.Limit
