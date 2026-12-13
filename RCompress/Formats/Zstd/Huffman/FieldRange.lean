import RCompress.Prefix.HighRanks
import RCompress.Pipeline.ByteLanes

namespace RCompress.Zstd.Huffman.Fields
open Wire PrefixCode PrefixCode.Numerals Forward

/-- Number of possible payload numerals for each width. Width zero
    denotes one absent entry. -/
def limit (k : Nat) :=
  if k ≤ 8 then 2^k else if k = 9 then 254 else if k ≤ 11 then 252 else 0

def FitsSlot (r : Reservoir) := r.data < limit r.size

def Reachable (r : Reservoir) :=
  ∃ b : Book, (∃ desc, BookSpec b desc) ∧ ∃ i < b.widths.length,
    lookup (table b) i = r

theorem info {b : Book} (i : Nat) (active : 0 < width b.widths i) :
    lookup (table b) i = ⟨numeral .longerFirst b.widths i (width b.widths i),width b.widths i⟩ := by
  obtain ⟨valid,w,code⟩ := Numerals.full b.ok i
  have bits := congrArg value code
  rw [word,high,List.reverse_reverse,value_low (numeral_fits _ b.ok (width_spec active)),
    Reservoir.bits,value_low valid] at bits
  rw [table,← bits,← w]

theorem threshold {b : Book} (ok : Compact b) (i : Nat) : FitsSlot (lookup (table b) i) := by
  obtain ⟨valid,w,_⟩ := Numerals.full b.ok i
  by_cases small : width b.widths i ≤ 8
  · rw [FitsSlot,table,limit,w,ite_eq_left small,← w]
    exact valid
  have pos : 0 < width b.widths i := by omega
  have le := (width_spec pos).depth_le b.ok
  have depth := ok.1
  have light : numeral .longerFirst b.widths i (width b.widths i) <
      capacity b.widths (width b.widths i) :=
    Nat.add_lt_add_left (width_spec pos).rank_lt _
  rw [FitsSlot,info i pos]
  dsimp only [limit]
  rw [ite_eq_right small]
  obtain ⟨k,eq⟩ : ∃ k, width b.widths i = k+1 := ⟨_,(Nat.sub_add_cancel pos).symm⟩
  rw [eq] at light le ⊢
  have := caps b.ok ok.2.2 ok.2.1 le
  split
  · omega
  split <;> omega

end RCompress.Zstd.Huffman.Fields
