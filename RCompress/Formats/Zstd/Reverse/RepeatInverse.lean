import RCompress.Formats.Zstd.Reverse.RepeatRequirement

namespace RCompress.Zstd.Backward

/-- Distinct update operations, even when duplicates make two
    of the resulting repeat triples agree. -/
inductive Move where
  | push
  | keep
  | swap
  | rotate
  | previous
  deriving Repr, DecidableEq, BEq, Inhabited

namespace Move

def allows (d : Nat) (r : Repeats) : Move → Prop
  | .push => 0 < d
  | .keep => r.first = d
  | .swap => r.second = d
  | .rotate => r.third = d
  | .previous => 0 < d ∧ r.first = d+1

instance (d : Nat) (r : Repeats) (m : Move) : Decidable (m.allows d r) := by
  cases m <;> unfold allows <;> infer_instance

def result (d : Nat) (r : Repeats) : Move → Repeats
  | .keep => ⟨d,r.second,r.third⟩
  | .swap => ⟨d,r.first,r.third⟩
  | .push | .rotate | .previous => ⟨d,r.first,r.second⟩

def pull (d : Nat) (q : Cube) (m : Move) : Need :=
  if fits q.first d then
    match m with
    | .push => if 0 < d then some ⟨q.second,q.third,none⟩ else none
    | .keep => some ⟨some d,q.second,q.third⟩
    | .swap => some ⟨q.second,some d,q.third⟩
    | .rotate => some ⟨q.second,q.third,some d⟩
    | .previous =>
      if 0 < d ∧ fits q.second (d+1) then some ⟨some (d+1),q.third,none⟩ else none
  else none

theorem matchSlot (d v : Nat) : fits (some d) v ↔ v = d := by simp [fits,eq_comm]

theorem free (v : Nat) : fits none v := .inl rfl

theorem inverse (d : Nat) (q : Cube) (r : Repeats) (m : Move) :
    accepts (m.pull d q) r ↔ m.allows d r ∧ q.Holds (m.result d r) := by
  cases m <;> simp only [pull,allows,Cube.Holds,result] <;>
    repeat' split
  all_goals simp only [accepts,Cube.Holds,matchSlot,free,and_true] <;> grind

theorem compatible {m : Move} {d : Nat} {q : Cube} {r : Repeats}
    (ok : accepts (m.pull d q) r) : (m.result d r).first = d ∧ fits q.first d := by
  have hit := ((inverse ..).mp ok).2.1
  cases m <;> exact ⟨rfl,hit⟩

end Move
end RCompress.Zstd.Backward
