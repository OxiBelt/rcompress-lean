import RCompress.Formats.Brotli.Staged.StageAtoms

namespace RCompress.Brotli.Staged
open Wire Wire.Script

variable {n m : Nat} {flag : Bool} {c : Code}

theorem runAtom (short : Limit.Short c 15) (maxRun : m ≤ 16) :
    Models (width flag) 1 (ask .run (mapRun c m)) (mapRun c m) := by
  apply read_ok
  intro pair xs accepted
  have ok := Grammar.run_append _ accepted []
  rw [mapRun,Grammar.run_bind] at ok
  obtain ⟨⟨v,r⟩,head,more⟩ := Option.bind_eq_some_iff.mp ok
  have := Limit.word short head
  have := floor flag
  rw [List.append_nil] at *
  dsimp only at more;split at more
  · cases more;simp only [List.length_nil] at *;omega
  split at more
  · rw [Grammar.run_bind] at more
    obtain ⟨⟨_,_⟩,pay,eq⟩ := Option.bind_eq_some_iff.mp more
    have := Limit.field pay
    cases eq;simp only [List.length_nil] at *;omega
  · cases more;simp only [List.length_nil] at *;omega

def gather (code : Code) (rle n : Nat) (rev : List (Nat × Nat)) : Plan (List (Nat × Nat)) := do
  if n = 0 then return rev.reverse
  let (v,k) ← ask .run (mapRun code rle)
  if 0 < k ∧ k ≤ n then gather code rle (n-k) ((v,k)::rev)
  else .bad
termination_by n
decreasing_by omega

def keepRuns (code : Code) (rle n : Nat) (rev : List (Nat × Nat)) (z : Nat × Nat) :
    Grammar (List (Nat × Nat)) :=
  if 0 < z.2 ∧ z.2 ≤ n then prepend (z::rev) (mapRuns code rle (n-z.2))
  else Grammar.reject

theorem unfoldRuns (nz : n ≠ 0) (rev : List (Nat × Nat)) (bs : Bits) :
    (mapRun c m >>= keepRuns c m n rev).run bs =
      (prepend rev (mapRuns c m n)).run bs := by
  rw [Grammar.run_bind,prepend,Grammar.run_bind,mapRuns,ite_eq_right nz,Grammar.run_bind]
  cases (mapRun c m).run bs with
  | none => rfl
  | some pair =>
    obtain ⟨⟨v,k⟩,r⟩ := pair
    dsimp only [keepRuns,Option.bind_some];split
    · simp only [prepend,Grammar.run_bind,Grammar.run_pure,Option.bind_assoc,List.reverse_cons,
        List.append_assoc,List.singleton_append]
      rfl
    · rfl

theorem gather_ok (short : Limit.Short c 15) (maxRun : m ≤ 16) (rev : List (Nat × Nat)) :
    Models (width flag) n (gather c m n rev) (prepend rev (mapRuns c m n)) := by
  induction n using Nat.strongRecOn generalizing rev with
  | ind n ih =>
    rw [gather];split
    next zero =>
      subst n
      refine ⟨trivial,fun bs => ?_⟩
      simp only [prepend,mapRuns,↓reduceIte,Grammar.run_bind,Grammar.run_pure,
        Option.bind_some,List.append_nil];rfl
    next nz =>
      apply Models.congr (g := mapRun c m >>= keepRuns c m n rev) _ (unfoldRuns nz rev)
      apply Models.weaken (k := n-1+1) _ (by omega)
      apply (runAtom short maxRun).bind (m := n-1)
      rintro ⟨v,k⟩ _ _
      dsimp only [keepRuns];split
      · exact (ih (n-k) (by omega) ((v,k)::rev)).weaken (by omega)
      · exact bad_ok

theorem runs_ok (short : Limit.Short c 15) (maxRun : m ≤ 16) :
    Models (width flag) n (gather c m n []) (mapRuns c m n) := by
  apply (gather_ok short maxRun []).congr
  intro bs
  simp only [prepend,Grammar.run_bind,List.reverse_nil,List.nil_append,Grammar.run_pure]
  cases (mapRuns c m n).run bs with
  | none => rfl
  | some p => cases p;rfl

end RCompress.Brotli.Staged
