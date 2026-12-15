import RCompress.Formats.Deflate.DInfoModel

namespace RCompress.Deflate.Describe.Pulse

def Bank.required (x : Bank) := 8*x.a + 9*x.b + 4*x.c + 5*x.d + 6*x.e

theorem lower (m : Nat) : (entry m).required ≤ m+1 := by
  unfold entry
  split
  next => simp [Bank.required]
  next long =>
    have cases : m%6 = 0 ∨ m%6 = 1 ∨ m%6 = 2 ∨ m%6 = 3 ∨ m%6 = 4 ∨ m%6 = 5 := by omega
    rcases cases with h|h|h|h|h|h <;> simp [Bank.required,h] <;> omega

theorem cap (xs : List Batch) : (collect xs).required ≤ (xs.map Batch.size).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have := lower b.more
    simp only [collect,Bank.required,Bank.add,List.map_cons,List.sum_cons,Batch.size] at *
    omega

theorem support (xs : List Batch) (w : Nat) :
    (stats xs w).required ≤ (xs.map Batch.size).sum := by
  apply Nat.le_trans (cap _)
  induction xs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    simp only [Joint.group,List.filter_cons,List.map_cons,List.sum_cons] at *
    split
    · simpa using Nat.add_le_add_left ih b.size
    next => omega

end RCompress.Deflate.Describe.Pulse

namespace RCompress.Deflate.Describe.Pulse

def six := [(7,4),(5,7),(4,7),(2,5),(2,7),(1,0)]

def matchesSix (x y : Bank) :=
  ∀ q ∈ six, x.read q.1 q.2 = y.read q.1 q.2

def second (x : Bank) := x.fixed+2*x.full+x.a+2*x.b+2*x.c+2*x.d+2*x.e

structure Along (x y : Bank) (u v : Nat) : Prop where
  fixed : x.fixed + 24*v = y.fixed + 24*u
  first : x.a + 33*u = y.a + 33*v
  second : x.b + 9*v = y.b + 9*u
  third : x.c + 10*u = y.c + 10*v
  fourth : x.d + 12*v = y.d + 12*u
  fifth : x.e + 9*u = y.e + 9*v
  last : x.full + 3*v = y.full + 3*u

set_option maxHeartbeats 1000000 in
theorem condition {x y : Bank} (agree : matchesSix x y) :
    Along x y (second x) (second y) := by
  have h₀ := agree (7,4) (by decide)
  have h₁ := agree (5,7) (by decide)
  have h₂ := agree (4,7) (by decide)
  have h₃ := agree (2,5) (by decide)
  have h₄ := agree (2,7) (by decide)
  have h₅ := agree (1,0) (by decide)
  simp [Bank.read,Bank.eval,cost] at h₀ h₁ h₂ h₃ h₄ h₅
  unfold second
  constructor <;> omega

theorem line {x y : Bank} (agree : matchesSix x y) :
    (x = y) ∨ 358 ≤ x.required ∨ 358 ≤ y.required := by
  obtain ⟨a,b,c,d,e,f,g⟩ := condition agree
  generalize second x = u at *
  generalize second y = v at *
  rcases Nat.lt_trichotomy u v with lo|eq|hi
  · right;left;unfold Bank.required;omega
  · left;cases x;cases y;dsimp only at *;congr 1 <;> omega
  · right;right;unfold Bank.required;omega

end RCompress.Deflate.Describe.Pulse

namespace RCompress.Deflate.Describe.Pulse
open Joint

theorem bounded {x y : Bank} (first : x.required < 358) (second : y.required < 358) :
    matchesSix x y ↔ x = y := by
  constructor
  · intro same
    rcases line same with ok|large|large
    · exact ok
    all_goals omega
  · rintro rfl;exact fun _ _ => rfl

theorem physical {b : Dynamic.Books} (ok : Dynamic.CountsOK b) (w : Nat) :
    (stats (batches (input b)) w).required < 358 := by
  have cap := support (batches (input b)) w
  rw [batch_size] at cap
  have := total_widths ok
  omega

theorem identifies {a b : Dynamic.Books} (left : Dynamic.CountsOK a) (right : Dynamic.CountsOK b)
    {w : Nat} (lo : 0 < w) (hi : w < 16) :
    (∀ t ∈ six, rates (batches (input a)) t.2 w t.1 = rates (batches (input b)) t.2 w t.1) ↔
      ∀ p, total p (group (batches (input a)) w) = total p (group (batches (input b)) w) := by
  rw [← all lo hi,← bounded (physical left w) (physical right w)]
  simp only [matchesSix,lookup _ lo hi]

end RCompress.Deflate.Describe.Pulse

namespace RCompress.Deflate.Describe.Pulse.Box

def left : Point 100 := (28,0,9,0,12,0,27)
def right : Point 100 := (0,33,0,10,0,9,0)

theorem collision :
    matchesSix (collect (input left)) (collect (input right)) ∧
    (collect (input left)).read 1 1 ≠ (collect (input right)).read 1 1 := by
  rw [generated,generated]
  unfold matchesSix
  decide +kernel

theorem cost :
    ((input left).map Batch.size).sum = 358 ∧
    ((input right).map Batch.size).sum = 358 ∧ (row right).required = 358 := by
  decide +kernel

end RCompress.Deflate.Describe.Pulse.Box
