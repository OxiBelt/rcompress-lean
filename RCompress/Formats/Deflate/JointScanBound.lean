import RCompress.Formats.Deflate.JointSelector

namespace RCompress.Deflate.JointFixed.Calendar
open LZ

theorem cells (w top : Nat) (q : Table) (k : Nat) :
    (run w top q k).live.size = farKey w+1 := by
  rw [bank,Buckets.build]
  have same (ds : List Nat) (b : Buckets.Bank) :
      (ds.foldl (Buckets.put w) b).size = b.size := by
    induction ds generalizing b with
    | nil => rfl
    | cons d ds ih =>
      rw [List.foldl_cons,ih,Buckets.put,Array.size_setIfInBounds]
  rw [same,Array.size_replicate]

theorem emitted_bound (w top : Nat) (q : Table) (k : Nat) :
    (run w top q k).tokens.length ≤ k*(farKey w+1) := by
  induction k with
  | zero => rw [Nat.zero_mul];exact Nat.le_refl _
  | succ k ih =>
    have h := cells w top q (k+1)
    rw [run] at h ⊢
    dsimp only at h ⊢
    rw [List.length_append,emit,List.length_map,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (Nat.le_trans (List.length_filterMap_le ..) (Nat.le_of_eq h))

def updates (q : Table) (top : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => updates q top k + (read q (top-k)).length

theorem counted (q : Table) (top : Nat) {k : Nat} (fit : k ≤ top+1) :
    updates q top k + count q (top+1-k) = count q (top+1) := by
  induction k with
  | zero => rw [updates,Nat.zero_add,Nat.sub_zero]
  | succ k ih =>
    rw [← ih (by omega),updates,
      show top+1-k = top-k+1 by omega,show top+1-(k+1) = top-k by omega,count]
    omega

theorem empty {top : Nat} {ss : List Span} {k : Nat}
    (short : ∀ s ∈ ss, k ≤ s.hi) (le : k ≤ top+1) :
    count (build top ss) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq : read (build top ss) k = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro d hit
      obtain ⟨s,mem,pos,_⟩ := (member (by omega : k ≤ top)).mp hit
      have := short s mem;omega
    rw [count,ih (fun s hit => by have := short s hit;omega) (by omega),eq];rfl

end RCompress.Deflate.JointFixed.Calendar

namespace RCompress.Deflate.JointFixed.Sweep
open LZ LZ.Wave Joint

theorem insertions (r : Request) (i : Nat) :
    Calendar.updates (Calendar.build (top r i) (spans r i)) (top r i) (top r i-2) =
      (spans r i).length := by
  have total := Calendar.total (top := top r i) (ss := spans r i) (fun _ mem => endpoint mem)
  have paid := Calendar.counted (top := top r i) (show top r i-2 ≤ top r i+1 by omega)
    (q := Calendar.build (top r i) (spans r i))
  have small : ∀ s ∈ spans r i, top r i+1-(top r i-2) ≤ s.hi := by
    intro s mem
    have h := (admitted mem).2.2.2
    omega
  rw [Calendar.empty small (by omega),Nat.add_zero,total] at paid
  exact paid

theorem proposals (r : Request) (i : Nat) :
    (edges r i).length ≤ 1+(top r i-2)*(farKey r.width+1) := by
  rw [edges,List.length_append,Calendar.copies]
  refine Nat.add_le_add ?_ (Calendar.emitted_bound ..)
  rw [Spans.literals,List.length_map]
  cases r.work.restricted.input[i]? <;> simp

end RCompress.Deflate.JointFixed.Sweep
