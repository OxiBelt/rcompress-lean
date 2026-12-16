import RCompress.Formats.Zstd.Huffman.Reduction.RewriteCost

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def choose (n r : Nat) : Distribution :=
  let k := (List.range (r+1)).minOn (fun i => (putCounts n (arrange n r i)).length) (by simp)
  arrange n r k

theorem chosen (n r : Nat) :
    ∃ k ≤ r, choose n r = arrange n r k ∧
      ∀ i ≤ r, (putCounts n (choose n r)).length ≤ (putCounts n (arrange n r i)).length := by
  let cost := fun i => (putCounts n (arrange n r i)).length
  let k := (List.range (r+1)).minOn cost (by simp)
  have hit : k ∈ List.range (r+1) := List.minOn_mem
  refine ⟨k,Nat.le_of_lt_succ (List.mem_range.mp hit),rfl,?_⟩
  intro i enough
  exact List.apply_minOn_le_of_mem (f := cost) (List.mem_range.mpr (Nat.lt_succ_of_le enough))

theorem solution {n r : Nat} (lo : r ≤ n) :
    Fits n (choose n r) ∧ count (choose n r) = r ∧
      (choose n r).length = r+(if n = r then 0 else 1) := by
  obtain ⟨k,le,h,_⟩ := chosen n r
  rw [h]
  exact ⟨(valid le lo).1,(valid le lo).2,size le⟩

theorem optimum {n : Nat} {ps : Distribution} {bs : Bits}
    (h : Counts n ps bs) :
    let p := choose n (count ps)
    Fits n p ∧ count p = count ps ∧ p.length ≤ ps.length ∧
      (putCounts n p).length ≤ bs.length := by
  obtain ⟨k,le,_,_,len,price⟩ := compact h
  obtain ⟨_,_,_,min⟩ := chosen n (count ps)
  obtain ⟨ok,keep,space⟩ := solution (unavoidable h).1
  rw [size le] at len
  exact ⟨ok,keep,space ▸ len,Nat.le_trans (min k le) price⟩

theorem interior :
    (putCounts 4 (arrange 4 3 1)).length = 7 ∧
    (putCounts 4 (arrange 4 3 0)).length = 8 ∧
    (putCounts 4 (arrange 4 3 3)).length = 8 := by decide +kernel

end RCompress.Zstd.Huffman.Reduction
