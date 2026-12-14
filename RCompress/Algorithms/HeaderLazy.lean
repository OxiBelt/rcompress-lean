import RCompress.Cost.HeaderOrder

namespace RCompress.Deflate.Race

structure Result (α : Type) where
  path : Path
  header : List α
  calls : Nat
  deriving Repr

variable {α : Type}

def retain (p : Price) (mx my : List α) : Result α :=
  if wins p mx.length my.length then ⟨.merged,my,2⟩
  else ⟨ordinary p mx.length,mx,2⟩

/-- Delayed suppliers are required to avoid doing both searches eagerly. -/
def run (p : Price) (a b : Nat) (u v : Unit → List α) : Result α :=
  if start p a b then
    let my := v ()
    if wins p a my.length then ⟨.merged,my,1⟩ else retain p (u ()) my
  else
    let mx := u ()
    if wins p mx.length b then retain p mx (v ()) else ⟨ordinary p mx.length,mx,1⟩

def reference (p : Price) (a b : Nat) (mx my : List α) : Result α :=
  ⟨select p mx.length my.length,if wins p mx.length my.length then my else mx,
    budget p a b mx.length my.length⟩

theorem simulation {p : Price} {a b : Nat} {u v : Unit → List α}
    (low : a ≤ (u ()).length) (high : b ≤ (v ()).length) :
    run p a b u v = reference p a b (u ()) (v ()) := by
  unfold run reference budget queries order retain select
  cases first : start p a b with
  | true =>
    simp only [↓reduceIte]
    split
    next ok => rw [ite_eq_left (monotone low (Nat.le_refl _) ok),
      ite_eq_left (monotone low (Nat.le_refl _) ok)]
    next => split <;> rfl
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    split
    next => split <;> rfl
    next no =>
      have miss : ¬ wins p (u ()).length (v ()).length :=
        fun yes => no (monotone (Nat.le_refl _) high yes)
      rw [ite_eq_right miss,ite_eq_right miss]

end RCompress.Deflate.Race
