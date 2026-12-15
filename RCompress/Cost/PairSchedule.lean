import RCompress.Formats.Deflate.PairedHeader

namespace RCompress.Deflate.Describe.Number.Cache
open Joint

def cost (r s d : Nat) (bs : List Batch) := (group bs 0).length + extra r s d bs

theorem rate (r s d : Nat) (xs : List Nat) :
    2*cost r s d (batches xs) ≤ xs.length + Finite.startCharge xs := by
  cases xs with
  | nil => simp [cost,extra,batches,group]
  | cons w ws =>
    have ih := rate r s d (ws.drop (span w ws))
    have len := congrArg List.length (Describe.after w ws).1
    rw [List.length_append,List.length_replicate] at len
    by_cases zero : w = 0
    · have stop : (ws.drop (span w ws)).head? ≠ some 0 := zero ▸ (Describe.after w ws).2
      rw [Finite.startCharge,ite_eq_right stop] at ih
      subst w
      rw [cost,extra,batches]
      simp only [Finite.startCharge,List.head?_cons,↓reduceIte,List.length_cons,group,
        List.filter_cons,beq_self_eq_true,Batch.size]
      simp only [cost,extra,group,Batch.size] at ih
      split
      next hit =>
        have long := (exception hit).1
        rw [List.length_cons];omega
      next => omega
    · rw [cost,extra,batches]
      simp [Finite.startCharge,group,zero,-List.filter_filter]
      simp only [cost,extra,group,Finite.startCharge] at ih
      split at ih <;> omega
termination_by xs.length
decreasing_by subst_vars;simp;omega

theorem limit (r s d : Nat) {b : Dynamic.Books} (ok : Dynamic.CountsOK b) :
    cost r s d (batches (input b)) ≤ 159 := by
  have a := rate r s d (input b)
  have b := total_widths ok
  unfold Finite.startCharge at a
  split at a <;> omega

theorem cells (bs : List Batch) (r : Nat) :
    (precompute bs r).size = 8 ∧ ∀ i, i < 8 →
      (((precompute bs r)[i]?).getD #[]).size = 8 := by
  simp [precompute];intro i h;simp [h]

def triples := (List.range 8).flatMap fun r =>
  (List.range 8).flatMap fun s => (List.range 8).map fun d => (r,s,d)

def requests (bs : List Batch) := (triples.map fun (r,s,d) => cost r s d bs).sum

theorem request_bound {b : Dynamic.Books} (ok : Dynamic.CountsOK b) :
    requests (batches (input b)) ≤ 81408 := by
  have len : triples.length = 512 := by decide +kernel
  have le := map_total (fun x : Nat × Nat × Nat =>
    cost x.1 x.2.1 x.2.2 (batches (input b))) triples 159 (fun _ _ => limit _ _ _ ok)
  rw [len] at le
  exact le

end RCompress.Deflate.Describe.Number.Cache
