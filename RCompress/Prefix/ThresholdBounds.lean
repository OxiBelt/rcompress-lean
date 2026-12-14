import RCompress.Prefix.ThresholdWidth
import RCompress.Prefix.HighRanks
import RCompress.Formats.Zstd.Huffman.Header

namespace RCompress.PrefixCode.Threshold
open Wire

def Full (ws : List Nat) := Fits ws 11 ∧ used ws 11 = 2^11 ∧ ws.length ≤ 256

instance (ws : List Nat) : Decidable (Full ws) := by unfold Full; infer_instance

variable {ws : List Nat} {d n k : Nat}

theorem extend (ok : Fits ws d) (filled : used ws d = 2^d) (le : d ≤ n) :
    used ws n = 2^n := by
  induction n with
  | zero => rwa [show 0 = d by omega]
  | succ n ih =>
    by_cases eq : n+1 = d
    · rwa [eq]
    have absent : n+1 ∉ ws := by intro mem; have := ok.2 _ mem; omega
    rw [used,ih (by omega),List.count_eq_zero_of_not_mem absent,Nat.pow_succ]
    omega

theorem from_book {b : Zstd.Huffman.Book} {xs : Bytes} (ok : Zstd.Huffman.BookSpec b xs) :
    Full b.widths := by
  obtain ⟨_,_,done⟩ := ok
  obtain ⟨valid,filled,len⟩ := done.capacity
  have cap := done.2.1
  have big := extend valid filled cap
  exact ⟨⟨Nat.le_of_eq big,fun w h => Nat.le_trans (valid.2 w h) cap⟩,big,len⟩

def bits (k : Nat) := if k < 8 then k+1 else 7

theorem byte (full : Full ws) (le : k ≤ 11) : openAt ws k ≤ 128 := by
  have lo := Numerals.population full.1 full.2.1 le
  have hi : Numerals.deep ws (k+1) ≤ 256 :=
    Nat.le_trans List.countP_le_length full.2.2
  unfold openAt
  omega

theorem field (full : Full ws) (le : k ≤ 10) : openAt ws k < 2^bits k := by
  rw [bits]
  split
  next =>
    have pos := Nat.two_pow_pos k
    rw [Nat.pow_succ]
    simp only [openAt,base]
    omega
  next large =>
    have cap := (Numerals.caps full.1 full.2.1 full.2.2 (k := k) (by omega)).2.1 (by omega)
    have eq := children full.1 (k := k) (by omega)
    change openAt ws (k+1) + ws.count (k+1) ≤ 254 at cap
    omega

theorem bottom (full : Full ws) : openAt ws 11 = 0 := by
  simp [openAt,base,full.2.1]

end RCompress.PrefixCode.Threshold
