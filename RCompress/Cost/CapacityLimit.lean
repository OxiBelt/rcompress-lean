import RCompress.Algorithms.CapacityBank

namespace RCompress.Zstd.Huffman.Dyadic
open PrefixCode

def cycles : Nat → List Nat
  | 0 => []
  | n+1 => List.range 7 ++ cycles n

def hard := cycles 32 ++ (List.replicate 29 0 ++ [0,5])

theorem actual : Complete hard ((hard ++ [5]).map (asWidth 11)) 11 := by
  have mass : Huffman.total hard = 2016+16 := by decide +kernel
  have len : hard.length = 255 := by decide +kernel
  refine ⟨by decide,by decide,Nat.le_of_eq len,by omega,by omega,5,by decide,by omega,?_,?_,rfl⟩
  · have bounded : (hard ++ [5]).all (· ≤ 11) = true := by decide +kernel
    simpa only [List.all_eq_true,decide_eq_true_eq] using bounded
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_range.mpr (by decide : 1 < 7))))

variable {ls : List Nat}

theorem cycleCost (ok : Full ls) (n : Nat) :
    bill ls (cycles n) = n*(ls.take 7).sum := by
  have all : (List.range 7).map (width ls) = ls.take 7 := by
    apply List.ext_getElem
    · simp [ok.size]
    · intro i h g
      have bound : i < ls.length := by simp at h;rw [ok.size];omega
      simp [width,List.getElem?_eq_getElem bound]
  induction n with
  | zero => simp [cycles,bill]
  | succ n ih =>
    rw [Nat.succ_mul,← ih]
    simp only [cycles,bill,List.map_append,all,List.sum_append,Nat.add_comm]

theorem hardCost (ok : Full ls) : cost ls hard = 32*(ls.take 7).sum + 29*width ls 0 := by
  have clip (ys zs : List Nat) : charged (ys ++ (zs ++ [0,5])) = ys ++ zs := by
    rw [← List.append_assoc]
    unfold charged
    rw [List.length_append,show [0,5].length = 2 from rfl,Nat.add_sub_cancel,List.take_left]
  rw [cost,hard,clip,← cycleCost ok]
  simp only [bill,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate_nat]

/-- The final five alphabet entries must each own at least one state.
    Both price inequalities are needed on the first seven. -/
theorem approx (ok : Full ls) :
    22 ≤ (ls.take 7).sum ∧ 25 ≤ (ls.take 7).sum + width ls 0 := by
  have split : PM.area 5 ls = PM.area 5 (ls.take 7) + PM.area 5 (ls.drop 7) := by
    unfold PM.area
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  rw [← PM.occupancy ok.active,ok.filled] at split
  have tail := (baseFloor (ls.drop 7)).1
  rw [List.length_drop,ok.size] at tail
  have support := sumK (ls := ls.take 7) (fun k m => ok.active k (List.mem_of_mem_take m))
  have head : width (ls.take 7) 0 = width ls 0 := by simp [width]
  rw [List.length_take,ok.size,head] at support
  omega

theorem tree_minimax (ok : Full ls) : 791 ≤ cost ls hard ∧ 107 ≤ size ls hard := by
  rw [size,hardCost ok]
  have := approx ok
  have := minimumHeader ok
  omega

theorem tree_sharp : cost (small hard) hard = 791 ∧ size (small hard) hard = 107 :=
  ⟨Nat.le_antisymm (tree_bound actual) (tree_minimax (small_ok _).1).1,
   Nat.le_antisymm (tree_payload actual) (tree_minimax (small_ok _).1).2⟩

end RCompress.Zstd.Huffman.Dyadic
