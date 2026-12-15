import RCompress.Formats.Deflate.OptimalBatch

namespace RCompress.Deflate.Describe.Finite.All
open Joint RCompress.Deflate.Dynamic

def probes (p : Prices) (bs : List Batch) :=
  (bs.map fun b => Number.Cut.attempts p b.value false b.size).sum

def weight (bs : List Batch) := (bs.map Batch.size).sum
def positive (bs : List Batch) := bs.filter (fun b => b.value != 0)

def reachable (r : Nat) (t : Cells) (h : Head) :=
  decide (headBits r h ≤ 128) && (cell t (128-headBits r h)).isSome

def asked (bs : List Batch) (r : Nat) :=
  let t := solveTable (rates bs r) symbols
  heads.filter (reachable r t)

def costAt (bs : List Batch) (r : Nat) (h : Head) :=
  probes (repeated r h.1 h.2.1 h.2.2) (group bs 0)

def inspected (bs : List Batch) :=
  ((List.range 8).map fun r => ((asked bs r).map (costAt bs r)).sum).sum

def charges (bs : List Batch) := 64*(positive bs).length + inspected bs

theorem split_cost (bs : List Batch) : weight (positive bs) + weight (group bs 0) = weight bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : x.value = 0
    all_goals
      simp [weight,group,positive,eq] at ih ⊢
      omega

theorem bounded (bs : List Batch) (p : Prices) : probes p bs ≤ weight bs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [probes,weight,List.map_cons,List.sum_cons] at ih ⊢
    exact Nat.add_le_add (Number.Cut.full _ _ _ (Nat.zero_lt_succ _)) ih

theorem one (p : Prices) (w n : Nat) (nonzero : w ≠ 0) :
    Number.Cut.attempts p w false (n+1) = 1 := by
  simp [Number.Cut.attempts,Number.Range,Number.Cut.take,Number.lanes,nonzero]

theorem exact (p : Prices) (bs : List Batch) (ok : ∀ b ∈ bs, b.value ≠ 0) :
    probes p bs = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp ok
    specialize ih tail
    rw [probes,List.map_cons,List.sum_cons,show Number.Cut.attempts p b.value false b.size = 1 from one _ _ _ first,List.length_cons]
    rw [probes] at ih;omega

theorem size_le (bs : List Batch) : bs.length ≤ weight bs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [weight,List.length_cons,List.map_cons,List.sum_cons,Batch.size] at *
    omega

end RCompress.Deflate.Describe.Finite.All
