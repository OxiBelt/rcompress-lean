import RCompress.Formats.Brotli.WindowAddress
import RCompress.Formats.Brotli.WordSlack

namespace RCompress.Brotli.Retention
open Resize

structure Budget where
  window : Nat := 0
  retained : Nat := 0
  fixed : Bool := false
  words : Words := .absent
  deriving Repr, BEq, DecidableEq, Inhabited

def Budget.Fits (p : Budget) (a d b k : Nat) :=
  p.window ≤ b ∧ p.retained ≤ k ∧ (p.fixed = true → b = a) ∧
    p.words.Fits (b-a) (d-k)

instance (p : Budget) (a d b k : Nat) : Decidable (p.Fits a d b k) := by
  unfold Budget.Fits;infer_instance

/-- The static slack uses the position *after* insertion. The LZ
    dictionary origin is measured from the end of its retained suffix. -/
def observe (a d : Nat) (s : Site) : Budget :=
  let m := min a s.position
  if s.distance ≤ m then {window := s.distance}
  else if s.distance ≤ m+d then
    ⟨m,s.distance-m,decide (a < s.position),.absent⟩
  else ⟨m,0,false,.one (s.position-a)⟩

def Budget.join (x y : Budget) : Budget :=
  ⟨max x.window y.window,max x.retained y.retained,x.fixed || y.fixed,x.words.join y.words⟩

variable {a d b k : Nat} {s : Site}

theorem hit (clip : k ≤ d) :
    (observe a d s).Fits a d b k ↔ address d a s = address k b s := by
  unfold observe address
  dsimp only
  repeat' split
  all_goals simp [Budget.Fits,Words.Fits] <;> omega

theorem joined (x y : Budget) (a d b k : Nat) :
    (x.join y).Fits a d b k ↔ x.Fits a d b k ∧ y.Fits a d b k := by
  simp only [Budget.Fits,Budget.join,Words.conjunction,Bool.or_eq_true,Nat.max_le]
  grind

end RCompress.Brotli.Retention
