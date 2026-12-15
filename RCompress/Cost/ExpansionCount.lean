import RCompress.Spec.RunCensusExact

namespace RCompress.Deflate.Describe.Number
open RCompress.Deflate.Dynamic

def grid (n : Nat) :=
  (List.range (n+1)).flatMap fun d =>
    (List.range (n/3+1)).flatMap fun r =>
      (List.range (n/3+1)).flatMap fun s =>
        (List.range (n/11+1)).map fun t => Counts.mk d r s t

def table (p : Prices) (w : Nat) (seed : Bool) (n : Nat) :=
  (grid n).filter fun c => decide (Legal p w seed n c)

def costs (p : Prices) (w : Nat) (seed : Bool) (n : Nat) :=
  (table p w seed n).map (bill p w)

variable {p : Prices} {w n k : Nat} {seed : Bool} {c : Counts}

theorem in_table : c ∈ table p w seed n ↔ Legal p w seed n c := by
  rw [table,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun ok => ⟨?_,ok⟩⟩
  have low := ok.1
  unfold Counts.least at low
  exact List.mem_flatMap.mpr ⟨c.d,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨c.r,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨c.s,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨c.t,List.mem_range.mpr (by omega),rfl⟩⟩⟩⟩

theorem costs_iff (small : w < 16) :
    k ∈ costs p w seed n ↔
      ∃ rs, Plan p (prior w seed) (List.replicate n w) rs ∧ cost p rs = k := by
  simp only [costs,List.mem_map,in_table,exact small]

theorem constant {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x, (f x).length = k) : (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons,List.length_append,ih,h,List.length_cons,Nat.succ_mul];omega

theorem count_grid (n : Nat) :
    (grid n).length = (n+1)*((n/3+1)*((n/3+1)*(n/11+1))) := by
  unfold grid
  rw [constant _ _ ((n/3+1)*((n/3+1)*(n/11+1))),List.length_range]
  intro d
  rw [constant _ _ ((n/3+1)*(n/11+1)),List.length_range]
  intro r
  rw [constant _ _ (n/11+1),List.length_range]
  intro s
  rw [List.length_map,List.length_range]

theorem steps (rs : List Run) : (tally rs).calls = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (increment r.symbol (tally rs)).calls = rs.length+1
    rw [← ih]
    unfold increment Counts.calls
    split <;> try split <;> try split
    all_goals dsimp only;omega

theorem size (small : w < 16) (ok : Legal p w seed n c) :
    (render w n c).length = c.calls := by
  rw [← steps,render,(construct small ok rfl).2]

end RCompress.Deflate.Describe.Number
