import RCompress.Algorithms.Credit.LastReference

namespace RCompress.LZ.Credit

/-- Forward scan. Leave the suffix alone once all possible source
    distances lie inside the already produced output. -/
def seek (w b offset best : Nat) : List Token → Nat
  | [] => best
  | t::ts =>
    if w ≤ b then best
    else seek w (b+t.size) (offset+1) (if (single t).seed ≤ b then best else offset+1) ts

def stop (p : Limits) (ts : List Token) := seek p.window 0 0 0 ts

variable {p : Limits} {h x : Bytes} {ts : List Token}

theorem fitsWindow (valid : Expands p h ts x) : (bill ts).seed ≤ p.window := by
  induction valid with
  | nil => exact Nat.zero_le _
  | cons step _ ih =>
    rw [cons,thenDo]
    exact Nat.max_le.mpr ⟨needBound step,Nat.le_trans (Nat.sub_le ..) ih⟩

theorem seek_eq (valid : Expands p h ts x) (b offset best : Nat) :
    seek p.window b offset best ts =
      if boundary b ts = 0 then best else offset+boundary b ts := by
  induction valid generalizing b offset best with
  | nil => rfl
  | @cons h t ts a y step rest ih =>
    rw [seek]
    split
    next early =>
      have enough := fitsWindow (Expands.cons step rest)
      have z := (free b (t::ts)).mpr (Nat.le_trans enough early)
      rw [ite_eq_left z]
    next =>
      rw [ih,boundary]
      by_cases small : (single t).seed ≤ b <;>
        by_cases none : boundary (b+t.size) ts = 0 <;>
          simp [small,none] <;> omega

theorem stop_eq (valid : Expands p h ts x) : stop p ts = boundary 0 ts := by
  rw [stop,seek_eq valid];split <;> omega

def steps (w b : Nat) : List Token → Nat
  | [] => 0
  | t::ts => if w ≤ b then 0 else 1+steps w (b+t.size) ts

theorem examines (valid : Expands p h ts x) (b : Nat) :
    steps p.window b ts ≤ min (p.window-b) ts.length := by
  induction valid generalizing b with
  | nil => exact Nat.zero_le _
  | @cons h t ts a y step rest ih =>
    have inc : 0 < t.size := by rw [← step.size];exact step.positive
    have := ih (b+t.size)
    rw [steps,List.length_cons];split <;> omega

end RCompress.LZ.Credit
