import RCompress.Formats.Zstd.Reverse.RepeatInverse

namespace RCompress.Zstd.Backward

/-- Decode the operation using only literal status, the proposed
    offset value and the actual distance of the token. -/
def select (l d v : Nat) : Option Move :=
  if v = 1 then some (if l = 0 then .swap else .keep)
  else if v = 2 then some (if l = 0 then .rotate else .swap)
  else if v = 3 then some (if l = 0 then .previous else .rotate)
  else if v = d+3 then some .push else none

def pull (l d v : Nat) (q : Need) : Need := do
  let m ← select l d v
  m.pull d (← q)

variable {l d v : Nat} {q : Need} {r s : Repeats}

theorem meaning :
    Transition r l v s ∧ s.first = d ↔
    ∃ m, select l d v = some m ∧ m.allows d r ∧ m.result d r = s := by
  cases r;cases s
  unfold select
  by_cases emp : l = 0
  · subst l
    simp only [ite_true]
    repeat' split
    all_goals simp only [Option.some.injEq,Move.allows,Move.result,Transition,Repeats.mk.injEq]
    all_goals grind
  · simp only [ite_eq_right emp]
    repeat' split
    all_goals simp only [Option.some.injEq,Move.allows,Move.result,Transition,Repeats.mk.injEq]
    all_goals grind

theorem iff_step : accepts (pull l d v q) r ↔
    ∃ s, Transition r l v s ∧ s.first = d ∧ accepts q s := by
  cases q with
  | none => cases e : select l d v <;> simp [pull,accepts,e]
  | some a =>
    cases e : select l d v with
    | none =>
      simp only [← and_assoc,meaning,e]
      simp [pull,e,accepts]
    | some m =>
      change accepts (pull l d v (some a)) r ↔ _
      have lhs : pull l d v (some a) = m.pull d a := by simp [pull,e]
      rw [lhs,Move.inverse]
      constructor
      · rintro ⟨ok,held⟩
        have h := meaning.mpr ⟨m,e,ok,rfl⟩
        exact ⟨_,h.1,h.2,held⟩
      · rintro ⟨s,t,dist,held⟩
        obtain ⟨z,found,ok,rfl⟩ := meaning.mp ⟨t,dist⟩
        cases Option.some.inj (e.symm.trans found)
        exact ⟨ok,held⟩

theorem aliases_iff : accepts (pull l d v q) r ↔
    ∃ s, (v,s) ∈ Zstd.aliases r l d ∧ accepts q s := by
  simp only [iff_step,Zstd.alias_iff,and_assoc]

theorem kind (x y : Nat) (same : x = 0 ↔ y = 0) :
    pull x d v q = pull y d v q := by
  by_cases zero : x = 0
  · rw [zero,same.mp zero]
  simp only [pull,select,ite_eq_right zero,ite_eq_right (mt same.mpr zero)]

theorem values (h : accepts (pull l d v q) r) : v ∈ [1,2,3,d+3] := by
  obtain ⟨s,ok,dist,_⟩ := iff_step.mp h
  have := ok.values
  simp;omega

end RCompress.Zstd.Backward
