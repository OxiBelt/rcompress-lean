import RCompress.Prefix.OmitTop

namespace RCompress.PrefixCode.PM

def vectors (b : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.range' 1 b).flatMap fun k => (vectors b n).map (k::·)

def admissible (n b : Nat) :=
  (vectors b n).filter fun ls => decide (area b ls ≤ 2^b)

variable {n b : Nat} {ws ls : List Nat}

theorem vectors_iff :
    ls ∈ vectors b n ↔ ls.length = n ∧ ∀ k ∈ ls, 0 < k ∧ k ≤ b := by
  induction n generalizing ls with
  | zero => simp [vectors];intro;subst_vars;simp
  | succ n ih =>
    cases ls with
    | nil => simp [vectors]
    | cons k ks =>
      simp [vectors,ih,and_assoc,and_comm,and_left_comm]
      grind

theorem admissible_iff (many : 2 ≤ n) : ls ∈ admissible n b ↔ Kraft n b ls := by
  rw [admissible,List.mem_filter,vectors_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨size,bound⟩,ok⟩
    exact ⟨size,fun _ m => (bound _ m).2,ok⟩
  · intro ok
    exact ⟨⟨ok.size,fun _ m => ⟨ok.positive many m,ok.depth _ m⟩⟩,ok.space⟩

def oracle (ws : Prices) (b : Nat) := (admissible ws.length b).minOn? (pathCost ws)

theorem oracle_agrees (many : 2 ≤ ws.length) (depth : 0 < b) (room : ws.length ≤ 2^b) :
    ∃ lengths, oracle ws b = some lengths ∧
      pathCost ws (fast ws b) = pathCost ws lengths := by
  have fit := (trained depth many room).kraft
  have mem := (admissible_iff many).mpr fit
  have hit := List.minOn?_eq_some_minOn (f := pathCost ws) (List.ne_nil_of_mem mem)
  rw [fast_eq depth many room]
  refine ⟨_,hit,Nat.le_antisymm ?_ (List.apply_minOn_le_of_mem mem)⟩
  exact (train_min depth room ((admissible_iff many).mp List.minOn_mem)).1

theorem sorted_price (ordered : Sorted ws) (many : 2 ≤ ws.length)
    (depth : 0 < b) (room : ws.length ≤ 2^b) :
    pathCost ws (fast ws b) = pathCost ws (complete ws b) := by
  rw [fast_eq depth many room]
  exact Nat.le_antisymm (train_min depth room (complete_ok ordered depth room)).1
    (complete_min ordered depth room (trained depth many room).kraft).1

set_option maxRecDepth 4096 in
theorem skewed :
    let w := [1,1,1,1,1,100]
    pathCost w (fast w 3) = 214 ∧ pathCost w (fast w 4) = 117 := by
  intro w
  have sorted : Sorted w := by simp [w,Sorted,List.pairwise_cons]
  rw [sorted_price sorted (by decide) (by decide) (by decide),
    sorted_price sorted (by decide) (by decide) (by decide)]
  decide +kernel

end RCompress.PrefixCode.PM
