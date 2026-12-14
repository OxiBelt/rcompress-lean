import RCompress.Prefix.ThresholdBounds

/-!
Abstract vector formulation. The k-th prefix appears at the high
end of a common window. It must be saturated before byte comparison.
No instruction set or cycle assumptions are made.
-/
namespace RCompress.PrefixCode.Threshold
open Wire

abbrev Row := Array UInt8

def row (ws : List Nat) : Row :=
  ((List.range 10).map fun i => (openAt ws (i+1)).toUInt8).toArray

def sample (n x i : Nat) := (min 255 (x / 2^(n-(i+1)))).toUInt8

def lane (a : Row) (n x i : Nat) : Bool := sample n x i < a[i]?.getD 0

def parallel (a : Row) (n x : Nat) := (List.range n).countP (lane a n x) + 1

def next (a : Row) (bs : Bits) : Option Bits :=
  let h := bs.take 11
  consume h.length (parallel a h.length (value h.reverse)) bs

variable {ws : List Nat} {n i : Nat} {bs : Bits}

theorem row_size (ws : List Nat) : (row ws).size = 10 := by simp [row]

theorem get (full : Full ws) (le : i < 11) :
    ((row ws)[i]?.getD 0).toNat = openAt ws (i+1) := by
  by_cases last : i = 10
  · subst i
    rw [Array.getElem?_eq_none (by rw [row_size]; decide)]
    exact (bottom full).symm
  · have := byte full (k := i+1) (by omega)
    rw [row,List.getElem?_toArray,List.getElem?_map,List.getElem?_range (by omega)]
    simp only [Option.map_some,Option.getD_some,UInt8.toNat_ofNat']
    omega

theorem projection (le : i ≤ n) (room : n ≤ bs.length) :
    rank bs n / 2^(n-i) = rank bs i := by
  have e := prefix_range (rank_spec (k := i) (by omega : i ≤ bs.length)) (rank_spec room)
    (List.take_prefix_take_left le)
  exact Nat.div_eq_of_lt_le e.1 e.2

theorem lane_eq (full : Full ws) (usedBits : i < n) (cap : n ≤ 11) (room : n ≤ bs.length) :
    lane (row ws) n (rank bs n) i = true ↔ pending ws bs (i+1) := by
  have hi := byte full (k := i+1) (by omega)
  rw [lane,decide_eq_true_eq,UInt8.lt_iff_toNat_lt,get full (by omega),sample,
    projection usedBits room,UInt8.toNat_ofNat']
  change min 255 (rank bs (i+1)) % 256 < openAt ws (i+1) ↔ rank bs (i+1) < openAt ws (i+1)
  omega

theorem parallel_eq (full : Full ws) (cap : n ≤ 11) (room : n ≤ bs.length) :
    parallel (row ws) n (rank bs n) = tally ws bs n := by
  have eq : (List.range n).countP (lane (row ws) n (rank bs n)) =
      (List.range n).countP (fun i => decide (pending ws bs (i+1))) := by
    apply List.countP_congr
    intro i mem
    rw [decide_eq_true_eq]
    exact lane_eq full (List.mem_range.mp mem) cap room
  rw [parallel,eq,tally,List.range_succ_eq_map,List.countP_cons,List.countP_map]
  simp only [first,decide_true,↓reduceIte]
  rfl

theorem next_eq (full : Full ws) (bs : Bits) :
    next (row ws) bs = skip ws 11 bs := by
  let n := (bs.take 11).length
  have cap : n ≤ 11 := by simp only [n,List.length_take]; omega
  have room : n ≤ bs.length := by simp only [n,List.length_take]; omega
  have e : rank bs n = value (bs.take 11).reverse := by
    unfold rank
    rw [show bs.take n = bs.take 11 by
      calc
        _ = (bs.take 11).take n := by rw [List.take_take,Nat.min_eq_left cap]
        _ = _ := List.take_length]
  rw [next,skip,← e,parallel_eq full cap room]

theorem book_eq {b : Zstd.Huffman.Book} (full : Full b.widths) (bs : Bits) :
    next (row b.widths) bs = (b.alphabet.parse bs).map Prod.snd := by
  rw [next_eq full]
  have len : skip b.widths 11 bs = skip b.widths b.depth bs := by
    apply Option.ext
    intro rest
    rw [skip_iff full.1,skip_iff b.ok]
  exact len.trans (skip_eq b.ok bs)

end RCompress.PrefixCode.Threshold
