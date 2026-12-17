import RCompress.Formats.Brotli.Snapshots.Pages.EndpointFrontier
import RCompress.Formats.Brotli.Snapshots.Pages.EndpointDecoder

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

namespace Ends

open Palette

theorem twoBytes {w : Nat} (le : w ≤ 4) (j : Nat) : (windowFee j w).bytes ≤ 2 := by
  rw [windowFee]
  split <;> simp only [IndexBits.needed] <;> omega

theorem nineBytes {w : Nat} (le : w ≤ 64) (j : Nat) : (windowFee j w).bytes ≤ 9 := by
  rw [windowFee]
  split <;> simp only [IndexBits.needed] <;> omega

theorem seven (u : Nat) {xs : List Nat} (few : ∀ x ∈ xs, x < 16)
    (small : xs.length ≤ 32768) {i : Nat} (hit : i < xs.length) :
    (labelsFee i (encode u xs)).bytes ≤ 7 := by
  have le : Narrow.width xs ≤ 4 := Narrow.minimum.mpr few
  rw [encode]
  split
  · exact Nat.le_trans (twoBytes le i) (by decide)
  next nonzero =>
    have pos := Nat.pos_of_ne_zero nonzero
    have idx := Page.valid hit (8*u)
    have member := List.mem_of_getElem? (atPage idx)
    have low : Narrow.width (chunk xs.toArray (8*u) (i/(8*u))) ≤ 4 :=
      Narrow.minimum.mpr fun _ mem => few _ (inherited (by omega) member mem)
    have limit : (directoryFee (build u xs).index.stride (i/(8*u))).bytes ≤ 5 := by
      rw [directoryFee]
      split
      · exact Nat.zero_le _
      · exact headerBound pos few small _
    have actual : ((build u xs).combined (i/(8*u))).2 ≤ 4 := by
      rw [sameHeader idx,header pos idx];exact low
    have scale : (build u xs).units = u := rfl
    simp only [labelsFee,scale,plus]
    exact Nat.add_le_add limit (twoBytes actual _)

theorem queryBound {book vs : List UInt64} (ok : Represents book vs)
    (few : book.length ≤ 16) (small : vs.length ≤ 32768) (u : Nat)
    {i : Nat} (h : i < vs.length) :
    (query (table u book vs) i).bytes ≤ 16 := by
  have low : ∀ x ∈ ranks book vs, x < 16 :=
    fun x mem => Nat.lt_of_lt_of_le (live ok mem) few
  have width : Narrow.width (book.map UInt64.toNat) ≤ 64 := by
    rw [Narrow.minimum,List.forall_mem_map]
    exact fun x _ => UInt64.toNat_lt x
  have a := seven u low (by simpa [ranks]) (i := i) (by simpa [ranks])
  exact Nat.add_le_add a (nineBytes width _)

end Ends

end RCompress.Brotli.Snapshots.Page
