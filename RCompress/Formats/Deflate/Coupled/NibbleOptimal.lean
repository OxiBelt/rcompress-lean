import RCompress.Formats.Deflate.Coupled.NibbleRoot

namespace RCompress.Deflate.Coupled.Nibble.Probe
open Wire

def other (i : Nat) :=
  if i = 0 then 235 else if i = 1 then 2 else if i = 2 then 1
  else if i ≤ 10 then 237 else if i ≤ 92 then (if i%2 = 1 then i+1 else i-1)
  else if i ≤ 100 then (if i = 93 then 94 else 93)
  else if i ≤ 138 then (if i = 103 then 104 else 103)
  else if i ≤ 230 then (if i ≤ 226 then i+4 else i-4)
  else if i = 235 then 0 else 3

def partner (a : Window) : Window := ⟨other a.val % 242,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
theorem collide : ∀ a : Window, immediate (observe a 8) = none →
    a ≠ partner a ∧ observe a 8 = observe (partner a) 8 := by decide +kernel

theorem costFormula (a : Window) :
    adaptive.cost a = if (immediate (observe a 8)).isSome then 1 else 2 := by
  simp only [Plan.cost,Plan.node,adaptive]
  cases immediate (observe a 8) with
  | some => rfl
  | none => cases right (observe a 8) <;> rfl

theorem shared {p : Plan} (ok : p.exact) {a b : Window} (diff : a ≠ b)
    (eq : observe a 8 = observe b 8) : p.cost a = 2 := by
  have same : p.node b = p.node a := by rw [Plan.node,Plan.node,uniqueRoot ok,eq]
  rw [Plan.cost]
  cases h : p.node a with
  | next => rfl
  | done v =>
    have l := ok a
    have r := ok b
    rw [h,Decision.answer] at l
    rw [same,h,Decision.answer] at r
    exact (diff (Fin.ext (l.symm.trans r))).elim

theorem pointwise {p : Plan} (ok : p.exact) (a : Window) : adaptive.cost a ≤ p.cost a := by
  rw [costFormula]
  cases h : immediate (observe a 8) with
  | some =>
    have lo (d : Decision) : 1 ≤ d.price := by cases d <;> simp [Decision.price]
    exact lo (p.node a)
  | none =>
    obtain ⟨diff,eq⟩ := collide a h
    rw [shared ok diff eq]
    decide

end RCompress.Deflate.Coupled.Nibble.Probe
