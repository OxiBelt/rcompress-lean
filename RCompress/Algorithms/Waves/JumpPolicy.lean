import RCompress.Algorithms.Waves.ExactJump

namespace RCompress.LZ.Wave.Local.Skip

inductive Mode where
  | scalar
  | single
  | powers
  | binary
  deriving BEq, Repr, DecidableEq

def options := [Mode.scalar,.single,.powers,.binary]

structure Policy (p : Nat) where
  choose : Nat → Nat → Nat
  sound : ∀ m cap, Safe p m cap (choose m cap)

def search (p n : Nat) : Mode → Policy p
  | .scalar => ⟨fun _ _ => 0,safe_zero p⟩
  | .single => ⟨fun m c => takeLevel m c (ladder p 1),fun m c => (picked p m c 1).1⟩
  | .powers =>
    let table := ladder p n
    ⟨fun m c => takeLevel m c table,fun m c => (picked p m c n).1⟩
  | .binary =>
    let table := ladder p n
    ⟨fun m c => longest m c table,fun m c => (best p m c n).1⟩

variable {p : Nat}

def quick (s : Policy p) : Policy p where
  choose m cap :=
    if p &&& m ≠ 0 then 0 else
    if m = 0 ∨ p = 0 then cap else s.choose m cap
  sound m cap := by
    split
    · exact safe_zero ..
    · split
      next empty =>
        refine ⟨Nat.le_refl _,(clear ..).mpr ?_⟩
        intro j _
        rcases empty with rfl|rfl <;> simp
      next => exact s.sound m cap

theorem cannot_skip (s : Policy p) (m cap : Nat) (live : p &&& m ≠ 0) :
    s.choose m cap = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro yes
  have bad := (clear ..).mp (s.sound m cap).2 0 yes
  exact live (by simpa using bad)

theorem advance (s : Policy p) (m cap : Nat) :
    s.choose m cap ≤ (quick s).choose m cap := by
  simp only [quick]
  split
  next hit => exact Nat.le_of_eq (cannot_skip s m cap hit)
  next =>
    split
    · exact (s.sound m cap).1
    · exact Nat.le_refl _

theorem optimum (p m cap n : Nat) (bound : cap < 2^n) :
    let k := (quick (search p n .binary)).choose m cap
    Safe p m cap k ∧ ∀ l, Safe p m cap l → l ≤ k := by
  refine ⟨(quick (search p n .binary)).sound m cap,?_⟩
  intro l ok
  exact Nat.le_trans ((best p m cap n).2.2 l ok (Nat.lt_of_le_of_lt ok.1 bound))
    (advance (search p n .binary) m cap)

end RCompress.LZ.Wave.Local.Skip
