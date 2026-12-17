import RCompress.Formats.Brotli.Snapshots.Pages.FieldDirectory

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

namespace Ends

def marks (widths : List Nat) := (widths.scanl (·+·) 0).tail

def point (idx : Narrow.Segment) (i : Nat) :=
  if i = 0 then 0 else idx.get (i-1)

theorem length (widths : List Nat) : (marks widths).length = widths.length := by
  simp [marks]

theorem atIndex {widths : List Nat} {i : Nat} (h : i < (marks widths).length) :
    (marks widths)[i] = (widths.take (i+1)).sum := by
  simp only [marks,List.getElem_tail,List.getElem_scanl,List.sum_eq_foldl]

theorem access {widths : List Nat} {i : Nat} (h : i ≤ widths.length) :
    point (compress (marks widths)) i = (widths.take i).sum := by
  cases i with
  | zero => simp [point]
  | succ i =>
    have lo : i < (marks widths).length := by rw [length];omega
    rw [point,ite_eq_right (by omega),Nat.add_sub_cancel,
      Narrow.at_index lo,atIndex lo]

theorem delta {widths : List Nat} {i : Nat} (h : i < widths.length) :
    let s := compress (marks widths)
    point s (i+1) - point s i = widths[i] := by
  simp only [access h,access (Nat.le_of_lt h),List.take_succ_eq_append_getElem h,
    List.sum_append,List.sum_singleton,Nat.add_sub_cancel_left]

theorem endWidth (xs : List Nat) : Narrow.width (marks xs) = Narrow.space xs.sum := by
  have both (n : Nat) : Narrow.width (marks xs) ≤ n ↔ Narrow.space xs.sum ≤ n := by
    rw [Narrow.minimum,space_iff]
    constructor
    · intro all
      by_cases h : xs.length = 0
      · rw [List.length_eq_zero_iff.mp h,List.sum_nil]
        exact Nat.two_pow_pos _
      · have last : xs.length-1 < (marks xs).length := by rw [length];omega
        have lt := all _ (List.getElem_mem last)
        rwa [atIndex last,Nat.sub_add_cancel (by omega : 1 ≤ xs.length),List.take_length] at lt
    · intro big v mem
      obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp mem
      rw [atIndex h]
      have eq := congrArg List.sum (List.take_append_drop (i+1) xs)
      rw [List.sum_append] at eq
      omega
  exact Nat.le_antisymm ((both _).mpr (Nat.le_refl _)) ((both _).mp (Nat.le_refl _))

theorem retained (xs : List Nat) :
    (compress (marks xs)).bytes.size = (Narrow.space xs.sum*xs.length+7)/8 := by
  rw [Narrow.length,endWidth,length]

end Ends

end RCompress.Brotli.Snapshots.Page
