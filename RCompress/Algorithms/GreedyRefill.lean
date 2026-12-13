import RCompress.Spec.RefillOracle

namespace RCompress.Wire.Machine.Refill.Problem
variable {σ α : Type} {p : Problem σ α} {i q : Nat} {old : List α} {c : Cursor σ}

theorem cursor (hit : p.result i = .more old c) : p.retained i = c.pending.length := by
  rw [result,reference,finish] at hit
  split at hit
  · contradiction
  split at hit
  · cases hit;rfl
  · contradiction

theorem target (hit : p.result i = .more old c) :
    p.front i = min p.input.length (i+amount p.limit c) := by rw [front,cursor hit];rfl

theorem next (hit : p.result i = .more old c) :
    p.result (p.front i) =
      Result.add old (p.reader.reference c ((p.input.drop i).take (amount p.limit c))) := by
  have eq : p.input.take (p.front i) = p.input.take i ++
      (p.input.drop i).take (amount p.limit c) := by
    rw [← List.take_add,target hit]
    rw [Nat.min_comm,← List.take_take,List.take_length]
  unfold result at *
  rw [eq,resume,hit];rfl

theorem remaining (hit : p.result i = .more old c) :
    (p.input.drop i).drop (amount p.limit c) = p.input.drop (p.front i) := by
  rw [List.drop_drop,target hit]
  by_cases le : i+amount p.limit c ≤ p.input.length
  · rw [Nat.min_eq_right le]
  · rw [List.drop_eq_nil_of_le (by omega),List.drop_eq_nil_of_le (by omega)]

structure Stop (p : Problem σ α) (q : Nat) : Prop where
  path : p.Path q (p.reach q)
  arrived : ¬p.active (p.reach q)
  earlier : ∀ k, k < q → p.active (p.reach k)

def count (p : Problem σ α) := (p.reader.loop p.limit p.start [] 0 p.input).2

theorem Stop.le (ok : p.Stop q) {r j : Nat} (other : p.Path r j) (done : ¬p.active j) : q ≤ r :=
  Nat.le_of_not_gt (fun lt => done (Problem.earlier other.bound (ok.earlier r lt)))

theorem optimal_from (p : Problem σ α) (fits : p.reader.Fits) (q : Nat) (old rev : List α)
    (c : Cursor σ) (seen : p.Path q (p.reach q))
    (earlier : ∀ k, k < q → p.active (p.reach k))
    (hit : p.result (p.reach q) = .more old c) :
    p.Stop (p.reader.loop p.limit c rev q (p.input.drop (p.reach q))).2 := by
  rw [loop]
  split
  next empty =>
    change p.Stop q
    refine ⟨seen,?_,earlier⟩
    intro a
    have := a.1
    have len := congrArg List.length empty
    rw [List.length_drop,List.length_nil] at len;omega
  next more =>
    have now : p.active (p.reach q) := by
      have size := List.length_pos_iff.mpr more
      rw [List.length_drop] at size
      exact ⟨by omega,by rw [hit];rfl⟩
    have step := possible fits now
    have route : p.Path (q+1) (p.reach (q+1)) := .more seen step
    have lower (k : Nat) (lt : k < q+1) : p.active (p.reach k) := by
      by_cases eq : k = q
      · rwa [eq]
      exact earlier k (by omega)
    have result := next hit
    dsimp only
    cases current : p.reader.reference c
        ((p.input.drop (p.reach q)).take (amount p.limit c)) with
    | bad =>
      rw [current] at result
      exact ⟨route,fun h => by
        have fail := h.2
        change (p.result (p.front (p.reach q))).waiting = true at fail
        rw [result] at fail;contradiction,lower⟩
    | done out rest =>
      rw [current] at result
      exact ⟨route,fun h => by
        have fail := h.2
        change (p.result (p.front (p.reach q))).waiting = true at fail
        rw [result] at fail;contradiction,lower⟩
    | more out branch =>
      rw [current] at result
      dsimp only
      rw [remaining hit]
      exact optimal_from p fits (q+1) (old++out) (out.reverse++rev) branch route lower result
termination_by p.input.length - p.reach q
decreasing_by
  rw [reach]
  have := step.advances
  have := now.1
  omega

theorem optimal (p : Problem σ α) (fits : p.reader.Fits) (ready : p.reader.Ready p.start) :
    p.Stop p.count :=
  optimal_from p fits 0 [] [] p.start .origin (by intros;omega)
    (by simp [result,reach,Machine.empty ready])

end RCompress.Wire.Machine.Refill.Problem
