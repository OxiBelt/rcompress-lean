import RCompress.Checksum.EndpointProfiles
import RCompress.Cost.ProbeFront

namespace RCompress.LZ

def Query.saves (q : Query) (cap : Nat) : Bool :=
  match q.token with
  | .lit _ => false
  | .copy d _ => 0 < d && d ≤ cap && q.count%d != 0

theorem Query.count_saved (q : Query) (cap : Nat) :
    (q.needs cap).length + (q.saves cap).toNat = (q.needs 0).length := by
  unfold needs saves
  cases q.token
  · rfl
  · simp only [Bool.toNat]
    split <;> simp <;> split <;> grind

def Query.cost? (q : Query) (crc : Bool) : Option Nat :=
  match q.token with
  | .lit _ => none
  | .copy d _ =>
    if q.saves (if crc then 4 else 2) then some (if crc then d+q.count%d else 1)
    else none

theorem Query.costBound {q : Query} {crc : Bool} {n : Nat} (pay : q.cost? crc = some n) :
    (if crc then 3 ≤ n ∧ n ≤ 7 else n = 1) := by
  rw [cost?] at pay
  cases eq : q.token with
  | lit => rw [eq] at pay;contradiction
  | copy d m =>
    cases crc
    · simp only [eq,Bool.false_eq_true,↓reduceIte] at pay ⊢
      split at pay
      · exact (Option.some.inj pay).symm
      · contradiction
    · simp only [eq,↓reduceIte] at pay ⊢
      split at pay
      next ok =>
        simp [saves,eq] at ok
        have := Nat.mod_lt q.count ok.1.1
        cases pay;omega
      next => contradiction

theorem prices {qs : List Query} (crc : Bool) :
    ∀ k ∈ qs.filterMap (Query.cost? · crc), 0 < k := by
  intro k mem
  obtain ⟨q,_,pay⟩ := List.mem_filterMap.mp mem
  have := Query.costBound pay
  split at this <;> omega

end RCompress.LZ
