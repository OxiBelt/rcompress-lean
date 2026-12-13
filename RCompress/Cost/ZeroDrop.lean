import RCompress.Formats.Zstd.FSE.LiveBuild
import RCompress.Formats.Zstd.Huffman.Dual

namespace RCompress.Zstd.FSE

def credits (total state : Nat) := min (state+1) (total-1)

variable {log cap index next x : Nat} {d : Description} {xs : Bytes} {bs : Wire.Bits}

theorem lowerZero {p r i m l : Nat} (lt : r < m) (earlier : r ≤ i) (small : m < 2^l)
    (none : ((Split.normalized l m).span r).width = 0)
    (eq : ((Split.normalized l m).span r).base = p) :
    credits (2^l) p < credits (2^l) i := by
  let h := Split.normalized l m
  have active : 0 < h.wide := Nat.sub_pos_of_lt Nat.lt_log2_self
  have width : (h.span r).width = 0 := none
  change (h.span r).base = p at eq
  rw [Split.span] at width eq
  split at width
  next => contradiction
  next narrow =>
    change h.log = 0 at width
    rw [ite_eq_right narrow] at eq
    dsimp only at eq
    rw [width,Nat.pow_zero,Nat.mul_one] at eq
    unfold credits;omega

theorem zeroStep (ok : DescriptionSpec log cap d xs)
    (edge : (build d.log d.weights).Edge index x next []) :
    credits (2^d.log) next < credits (2^d.log) index := by
  obtain ⟨band,hit,base,extra⟩ := edge
  have width : band.width = 0 := by simpa using extra.1.symm
  have offset := (Wire.prefix_iff.mp extra).1
  rw [width] at offset
  have eq : band.base = next := by omega
  have len := (Array.getElem?_eq_some_iff.mp hit).choose
  rw [build_size] at len
  have lo := ok.valid.1
  have fits := ok.valid.2.2.2.2.2
  have here : index < (symbols d.log d.weights).toList.length := by
    simpa [symbols,scatter_size] using len
  have found := List.getElem?_eq_getElem here
  have prior := Compact.rank found
  rw [symbols_count (by omega) fits] at prior
  have small := strict_mass ok.valid.2.2.2.2.1 (symbols d.log d.weights).toList[index]
  rw [(putCounts_spec fits).mass] at small
  rw [built_at (by omega) fits found] at hit
  cases hit
  refine lowerZero prior ?_ small width eq
  exact Nat.le_trans List.count_le_length (List.length_take_le ..)

end RCompress.Zstd.FSE
