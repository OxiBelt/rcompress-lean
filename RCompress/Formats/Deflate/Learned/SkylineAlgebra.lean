import RCompress.Formats.Deflate.Learned.SkylineSorted

namespace RCompress.Deflate.Learned.Skyline
open RCompress.Deflate.Dynamic

/-- The two terms point in opposite directions at dispatch. -/
structure Limits where
  lane : Nat
  cost : Nat
  deriving Repr, BEq

def neutral : Limits := ⟨0,29⟩
def cell (b : Books) (w d : Nat) : Limits := ⟨min w d,fee b d⟩
def combine (u v : Limits) : Limits := ⟨max u.lane v.lane,min u.cost v.cost⟩

theorem assoc (x y z : Limits) : combine (combine x y) z = combine x (combine y z) := by
  simp only [combine,Nat.max_assoc,Nat.min_assoc]

theorem comm (x y : Limits) : combine x y = combine y x := by
  simp only [combine,Nat.max_comm x.lane y.lane,Nat.min_comm x.cost y.cost]

theorem twice (x : Limits) : combine x x = x := by simp [combine]

def summary (b : Books) (w : Nat) : List Nat → Limits
  | [] => neutral
  | x::xs => combine (cell b w x) (summary b w xs)

variable {b : Books} {w i : Nat} {xs : List Nat}

theorem bound (b : Books) (w : Nat) (xs : List Nat) :
    (summary b w xs).lane ≤ w ∧ (summary b w xs).cost ≤ 29 := by
  induction xs with
  | nil => exact ⟨Nat.zero_le _,Nat.le_refl _⟩
  | cons x xs ih =>
    rw [summary,combine,cell]
    dsimp only;omega

theorem unit (x : Limits) (small : x.cost ≤ 29) : combine neutral x = x := by
  simp [combine,neutral,Nat.min_eq_right small]

theorem joined (b : Books) (w : Nat) (xs ys : List Nat) :
    summary b w (xs++ys) = combine (summary b w xs) (summary b w ys) := by
  induction xs with
  | nil => exact (unit _ (bound b w ys).2).symm
  | cons x xs ih => rw [List.cons_append,summary,summary,ih,assoc]

theorem betterLane (b : Books) (w : Nat) (xs : List Nat) (x : Nat) :
    (summary b w xs).lane < x ↔ 0 < x ∧ ∀ d ∈ xs, min w d < x := by
  induction xs with
  | nil => simp [summary,neutral]
  | cons d ds ih =>
    simp only [summary,combine,cell,Nat.max_lt,ih,List.forall_mem_cons,and_left_comm]

theorem cheaper (b : Books) (w : Nat) (xs : List Nat) (x : Nat) :
    x < (summary b w xs).cost ↔ x < 29 ∧ ∀ d ∈ xs, x < fee b d := by
  induction xs with
  | nil => simp [summary,neutral]
  | cons d ds ih =>
    simp only [summary,combine,cell,Nat.lt_min,ih,List.forall_mem_cons,and_left_comm]

end RCompress.Deflate.Learned.Skyline
