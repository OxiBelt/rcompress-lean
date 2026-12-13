import RCompress.Formats.Zstd.Huffman.BankWire

namespace RCompress.Zstd.Huffman.Training
open PrefixCode

variable {ls : List Nat} {d b : Nat}

/-- Completeness is invariant under removal of empty deepest levels. -/
theorem scaleDown (depth : d ≤ b) (live : ∀ k ∈ ls, k ≤ d)
    (full : used ls b = 2^b) : used ls d = 2^d := by
  induction b with
  | zero =>
    have : d = 0 := by omega
    rwa [this]
  | succ b ih =>
    by_cases eq : d = b+1
    · rwa [eq]
    have none : b+1 ∉ ls := fun m => by have := live _ m;omega
    rw [used,List.count_eq_zero.mpr none,Nat.pow_succ] at full
    exact ih (by omega) (by omega)

theorem invert {x : Nat} (bound : x ≤ d) :
    asWidth d x ≤ d ∧ asWidth d (asWidth d x) = x := by
  by_cases h : x = 0
  · simp [h,asWidth]
  have pos : d+1-x ≠ 0 := by omega
  simp [asWidth,h,pos];omega

def spell (ls : List Nat) (d : Nat) := ls.dropLast.map (asWidth d)

/-- Characterize explicit weights by a complete width vector with active
    final symbol and an attained maximum. Zeros may occur anywhere else. -/
theorem express (full : used ls d = 2^d) (peak : d ∈ ls)
    (range : ∀ k ∈ ls, k ≤ d) (cap : d ≤ 11) (len : ls.length ≤ 256)
    (last : 0 < width ls (ls.length-1)) : Complete (spell ls d) ls d := by
  have nonempty : ls ≠ [] := List.ne_nil_of_mem peak
  have pos : 0 < ls.length := List.length_pos_iff.mpr nonempty
  rw [width,List.getElem?_eq_getElem (show ls.length-1 < ls.length by omega),
    Option.getD_some,← List.getLast_eq_getElem nonempty] at last
  let z := ls.getLast nonempty
  have fit : z ≤ d := range z (List.getLast_mem nonempty)
  have active : 0 < z := last
  have large : 0 < d := by omega
  have lo : 0 < asWidth d z := by
    rw [asWidth,ite_eq_right (Nat.ne_of_gt active)];omega
  have join : spell ls d ++ [asWidth d z] = ls.map (asWidth d) := by
    have m := congrArg (List.map (asWidth d)) (List.dropLast_concat_getLast nonempty)
    rw [List.map_append] at m
    exact m
  have bound : ∀ i ∈ ls.map (asWidth d), i ≤ d := by
    intro i mem
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp mem
    exact (invert (range _ m)).1
  have double : (ls.map (asWidth d)).map (asWidth d) = ls := by
    rw [List.map_map]
    have eq : ∀ k ∈ ls, (asWidth d ∘ asWidth d) k = id k := by
      exact fun k m => (invert (range k m)).2
    rw [List.map_congr_left eq,List.map_id]
  have mass := mass_capacity d _ bound
  rw [double,full,← join] at mass
  have totalEq : total (spell ls d) + 2^(asWidth d z-1) = 2^d := by
    simpa [total,weightMass,Nat.ne_of_gt lo] using mass.symm
  have gap := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sub_le_sub_right (invert fit).1 1)
  have power : 2^d = 2^(d-1)*2 := by rw [← Nat.pow_succ,show (d-1).succ = d by omega]
  have positive := Nat.two_pow_pos (asWidth d z-1)
  refine ⟨large,cap,by simp [spell];omega,by omega,by omega,asWidth d z,lo,totalEq,?_,?_,?_⟩
  · rw [join];exact bound
  · rw [join]
    exact List.mem_map.mpr ⟨d,peak,by simp [asWidth,Nat.ne_of_gt large]⟩
  · rw [join,double]

end RCompress.Zstd.Huffman.Training
