import RCompress.Formats.Brotli.Segmentation.TransitionDigits

namespace RCompress.Brotli.Segment

def table (d : Nat) (xs : List Nat) := encode d (fun q => run q xs) d

def merge (d a b : Nat) := encode d (fun q => digit d b (digit d a q)) d

variable {d q a b c : Nat} {xs ys : List Nat}

theorem validTable (h : Accepts d xs) : table d xs < d^d :=
  limit (fun _ i => stays h i)

theorem look (h : Accepts d xs) (lo : q < d) :
    digit d (table d xs) q = run q xs :=
  read (fun _ i => stays h i) lo

theorem append_ok (a : Accepts d xs) (b : Accepts d ys) : Accepts d (xs++ys) :=
  List.forall_mem_append.mpr ⟨a,b⟩

theorem merge_eq (a : Accepts d xs) (b : Accepts d ys) :
    merge d (table d xs) (table d ys) = table d (xs++ys) := by
  apply same
  intro q h
  rw [look a h,look b (stays a h),append]

theorem indexBound (pos : 0 < d) (x q : Nat) : digit d x q < d := Nat.mod_lt _ pos

theorem mergeBound (pos : 0 < d) (a b : Nat) : merge d a b < d^d :=
  limit (fun _ _ => indexBound pos _ _)

theorem lookupMerge (lo : q < d) (a b : Nat) :
    digit d (merge d a b) q = digit d b (digit d a q) :=
  read (fun _ _ => indexBound (Nat.zero_lt_of_lt lo) _ _) lo

theorem associative (d a b c : Nat) :
    merge d (merge d a b) c = merge d a (merge d b c) := by
  apply same
  intro q h
  rw [lookupMerge h,lookupMerge (indexBound (Nat.zero_lt_of_lt h) _ _)]

theorem identity (pos : 0 < d) (bound : a < d^d) :
    merge d (table d []) a = a ∧ merge d a (table d []) = a := by
  have empty : Accepts d [] := by simp [Accepts]
  constructor
  · refine Eq.trans ?_ (repack pos bound)
    exact same fun i lt => by rw [look empty lt,run_nil]
  · refine Eq.trans ?_ (repack pos bound)
    exact same fun i _ => by rw [look empty (indexBound pos _ _),run_nil]

theorem sameTable (u : Accepts d xs) (v : Accepts d ys) :
    table d xs = table d ys ↔ ∀ q < d, run q xs = run q ys := by
  constructor
  · intro eq q h
    rw [← look u h,eq,look v h]
  · exact fun h => same h

end RCompress.Brotli.Segment
