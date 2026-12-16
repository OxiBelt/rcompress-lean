import RCompress.Formats.Zstd.Reverse.AnchorAttainment

namespace RCompress.Zstd.Backward.Anchor.Cycle
open RCompress.Zstd.Seq

def part (d : Nat) : List Request := [⟨16,d⟩,⟨0,d⟩]
def chunk := part 16 ++ part 15 ++ part 14 ++ part 13
def actual := [19,19,18,18,17,17,16,16]
def wish := [19,1,18,1,17,1,16,1]
def endReal : Repeats := ⟨13,13,14⟩
def endGuess : Repeats := ⟨13,14,15⟩

def reps {α : Type} (xs : List α) : Nat → List α
  | 0 => []
  | n+1 => xs ++ reps xs n

theorem cut {r t : Repeats} {vs : List Nat} {xs ys : List Request}
    (ok : Realizes r (xs++ys) vs t) : ∃ a s b, Realizes r xs a s ∧ Realizes s ys b t ∧ vs = a++b := by
  induction xs generalizing r vs with
  | nil => exact ⟨[],r,vs,.nil _,ok,rfl⟩
  | cons q xs ih =>
    rw [List.cons_append] at ok
    cases ok with
    | @cons _ _ _ _ _ v _ edge dist tail =>
      obtain ⟨a,s,b,l,h,rfl⟩ := ih tail
      exact ⟨v::a,s,b,.cons edge dist l,h,rfl⟩

theorem unique {r t : Repeats} {vs : List Nat} {n : Nat}
    (enter : r = initial ∨ r = endReal)
    (ok : Realizes r (reps chunk n) vs t) : vs = reps actual n := by
  induction n generalizing r vs with
  | zero =>
    rw [reps] at ok
    cases ok;rfl
  | succ n ih =>
    rw [reps] at ok
    obtain ⟨a,s,b,left,right,rfl⟩ := cut ok
    have check : assignments r chunk = [(actual,endReal)] := by
      rcases enter with rfl|rfl <;> decide +kernel
    have hit := assignments_iff.mpr left
    rw [check,List.mem_singleton,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl⟩ := hit
    rw [ih (.inr rfl) right,reps]

theorem projection {b : Repeats} (enter : b = initial ∨ b = endGuess) (n : Nat) :
    predict b (reps chunk n) = reps wish n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [reps,reps]
    have eq : predict b (chunk ++ reps chunk n) = wish ++ predict endGuess (reps chunk n) := by
      rcases enter with rfl|rfl <;> rfl
    rw [eq,ih (.inr rfl)]

theorem period (n : Nat) :
    offsetPrice (reps actual (n+1)) = 72*n+67 ∧
    offsetPrice (reps wish (n+1)) = 56*n+51 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have left : offsetPrice (reps actual (n+1+1)) =
        72 + offsetPrice (reps actual (n+1)) := by
      change 9+(9+(9+(9+(9+(9+(9+(9+offsetPrice (reps actual (n+1))))))))) = _
      omega
    have right : offsetPrice (reps wish (n+1+1)) =
        56 + offsetPrice (reps wish (n+1)) := by
      change 9+(5+(9+(5+(9+(5+(9+(5+offsetPrice (reps wish (n+1))))))))) = _
      omega
    omega

theorem gap {n : Nat} {t : Repeats} {vs : List Nat} (ok : Realizes initial (reps chunk n) vs t) :
    offsetPrice vs = offsetPrice (predict initial (reps chunk n))+16*n := by
  rw [unique (.inl rfl) ok,projection (.inl rfl)]
  cases n with
  | zero => rfl
  | succ n => have := period n;omega

end RCompress.Zstd.Backward.Anchor.Cycle
