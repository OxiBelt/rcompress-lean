import RCompress.Experiments.LongPair

namespace RCompress.Deflate.Describe.Number.Cache
open Joint

def evaluate (l : Nat) : List Pair → Option Nat
  | [] => some 0
  | u::us => Joint.plus (u.read l) (evaluate l us)

def summaries (bs : List Batch) (r s d : Nat) :=
  (group bs 0).map fun b => endpoint r s d b.size

abbrev Grid := Array (Array (List Pair))

def precompute (bs : List Batch) (r : Nat) : Grid :=
  Array.ofFn fun s : Fin 8 => Array.ofFn fun d : Fin 8 => summaries bs r s.val d.val

def access (a : Grid) (s d l : Nat) :=
  evaluate l (((a[s]?).getD #[])[d]?.getD [])

theorem response (bs : List Batch) (r s d : Nat) {l : Nat} (active : l < 8) :
    evaluate l (summaries bs r s d) = zeros bs r s l d := by
  have localCost (xs : List Batch) (zero : ∀ b ∈ xs, b.value = 0) :
      evaluate l (xs.map (fun b => endpoint r s d b.size)) =
        Cut.total (repeated r s l d) xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp zero
      rw [List.map_cons,evaluate,ih rest,replay_fast _ _ _ _ (by omega),Cut.total,first]
      rfl
  have inj : ∀ b ∈ group bs 0, b.value = 0 :=
    fun _ h => beq_iff_eq.mp (List.mem_filter.mp h).2
  rw [summaries,localCost _ inj,Cut.same,Finite.total_eq
    (show repeated r s l d 18 ≤ 7 from Nat.le_of_lt_succ active)
    (Finite.All.group_ok bs (by decide : 0 < 16))]
  rfl

theorem lookup (bs : List Batch) (r : Nat) {s d l : Nat}
    (first : s < 8) (last : d < 8) (active : l < 8) :
    access (precompute bs r) s d l = zeros bs r s l d := by
  simp [access,precompute,first,last,response bs r s d active]

end RCompress.Deflate.Describe.Number.Cache
