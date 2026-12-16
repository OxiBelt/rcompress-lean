import RCompress.Formats.Zstd.Joint.ModelGap
import RCompress.Formats.Zstd.Joint.LayoutFacts

namespace RCompress.Zstd.Joined.Stored.Gap
open LZ RCompress.Zstd.Quotient

def penalty (n : Nat) :=
  if n < 39 then 0 else if n < 416 then 1 else if n < 4480 then 2
  else if n < 101632 then 3 else 4

theorem budget {l c n : Nat} (tokens : l+3*c ≤ n) (room : l+7 ≤ n) :
    literalHeader l + Quotient.amount c ≤ 2 + penalty n := by
  unfold literalHeader Quotient.amount penalty
  repeat' split
  all_goals omega

theorem four (n : Nat) : penalty n ≤ 4 := by
  unfold penalty;repeat' split
  all_goals omega

theorem improved (n : Nat) : penalty n ≤ BitPath.overhead n := by
  unfold penalty BitPath.overhead literalHeader Quotient.amount
  repeat' split
  all_goals omega

theorem interval (n : Nat) : penalty n = 0 ↔ n ≤ 38 := by
  unfold penalty;repeat' split
  all_goals omega

def trial (n : Nat) : Nat × Nat :=
  if n < 39 then (2,1) else if n < 416 then (32,1) else if n < 4480 then (32,128)
  else if n < 101632 then (4096,128) else (4096,32512)

/-- Sharpness here concerns the two count inequalities alone. -/
theorem sharp {n : Nat} (enough : 9 ≤ n) :
    let q := trial n
    2 ≤ q.1 ∧ 1 ≤ q.2 ∧ q.1+3*q.2 ≤ n ∧ q.1+7 ≤ n ∧
    literalHeader q.1 + Quotient.amount q.2 = 2 + penalty n := by
  simp only [trial,penalty]
  repeat' split
  all_goals simp [literalHeader,Quotient.amount] <;> omega

variable {ts us : List Token} {v : Bytes}

theorem bound (valid : Expands Group.limits [] ts v) (small : v.length ≤ 131072)
    (low : BitPath.score ts/8 + 4 < v.length) :
    (body ts).length ≤ BitPath.score ts/8 + 4 + penalty v.length := by
  have ⟨pos,le⟩ := active valid low
  have := variable_fee valid small pos
  have := budget (Compact.Layout.used valid) le
  omega

theorem transfer (valid : Expands Group.limits [] ts v)
    (other : Expands Group.limits [] us v) (small : v.length ≤ 131072)
    (low : BitPath.score ts ≤ BitPath.score us) :
    let n := (selectBlock true v).payload.length
    min n (body ts).length ≤ min n (body us).length + penalty v.length := by
  have cap := select_no_larger true v
  rw [Block.length] at cap
  by_cases win : (body us).length < (selectBlock true v).payload.length
  · have le := (known other small).2 win
    have := bound valid small (by omega)
    dsimp only;omega
  · dsimp only;omega

end RCompress.Zstd.Joined.Stored.Gap
