import RCompress.Cost.ObligatoryWords

namespace RCompress.Deflate.Describe.Obligation
open RCompress.Deflate.Dynamic

variable {p : Prices} {w k : Nat} {xs : List Nat} {rs : List Run}

theorem mark_once (w k : Nat) :
    changes none (List.replicate (k+1) w) = [w] := by
  have h := run none k w []
  simpa [visit,changes] using h

theorem per_run (path : Plan p none (List.replicate (k+1) w) rs) :
    Paid p (required ⟨w,k⟩) rs := by
  simp only [required,manyRequired]
  split
  next short =>
    rcases short with low|⟨rfl,pos⟩
    · exact tiny path (by rw [List.length_replicate];omega)
    · exact three path pos
  next =>
    have base := budget path
    rw [mark_once] at base
    exact base

theorem compose {xs : List Nat} {rs : List Run} (path : Plan p none xs rs) : Paid p (list xs) rs := by
  cases xs with
  | nil =>
    rw [path.nil,list,batches]
    exact empty _
  | cons w ws =>
    have eq : w::ws = List.replicate (span w ws+1) w ++ ws.drop (span w ws) := by
      rw [List.replicate_succ,List.cons_append,← (after w ws).1]
    rw [eq] at path
    obtain ⟨a,b,rfl,first,second⟩ := path.split (Nat.zero_lt_succ _) (after w ws).2
    have tail : Plan p none (ws.drop (span w ws)) b := by
      have change := (after w ws).2
      cases h : ws.drop (span w ws) with
      | nil =>
        rw [h] at second
        rw [second.nil];exact .empty _
      | cons u us =>
        rw [h] at change second
        exact second.changed (by intro same;exact change same.symm)
    rw [list,batches,List.flatMap_cons]
    exact (per_run first).join (compose tail)
termination_by xs.length
decreasing_by subst_vars;simp;omega

end RCompress.Deflate.Describe.Obligation
