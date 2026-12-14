import RCompress.Algorithms.BudgetFields
import RCompress.Formats.Brotli.WindowFloor

namespace RCompress.Brotli.Retention

/-- Require positive slack at every static site before trading away
    the first dictionary byte. -/
def Words.movable : Words → Bool
  | .absent => false
  | .one n | .varied n => decide (0 < n)

def Budget.movable (p : Budget) := !p.fixed && p.words.movable

/-- With a unique slack the final declaration may pass the last
    attainable discount. Otherwise the discount is a hard ceiling. -/
def Budget.credit (p : Budget) (d : Nat) :=
  match p.words with
  | .absent => 0
  | .one t | .varied t => min t (d-p.retained)

def Budget.plateau (p : Budget) (d : Nat) :=
  match p.words with
  | .one t => decide (t ≤ d-p.retained)
  | _ => false

def Budget.base (p : Budget) (d : Nat) :=
  match p.words with
  | .absent => p.retained
  | _ => d

def Budget.Valid (p : Budget) (a d : Nat) :=
  p.window ≤ a ∧ p.retained ≤ d ∧
    (p.fixed = true → p.window = a) ∧ (p.words.movable = true → p.window = a)

variable {p : Budget} {a d b k : Nat}

theorem initial (a d : Nat) : Budget.Valid {} a d := by
  simp [Budget.Valid,Words.movable]

theorem pair_move {u v : Words} (yes : (u.join v).movable) :
    u.movable = true ∨ v.movable = true := by
  cases u <;> cases v <;> simp [Words.join,Words.movable] at yes ⊢ <;> grind [Words.movable]

theorem merge_valid {q : Budget} (x : p.Valid a d) (y : q.Valid a d) :
    (p.join q).Valid a d := by
  obtain ⟨wx,dx,px,mx⟩ := x
  obtain ⟨wy,dy,py,my⟩ := y
  simp only [Budget.join,Budget.Valid,Bool.or_eq_true]
  refine ⟨by omega,by omega,?_,fun h => ?_⟩
  · rintro (h|h)
    · have := px h;omega
    · have := py h;omega
  · rcases pair_move h with u|v
    · have := mx u;omega
    · have := my v;omega

theorem valid_site (a d : Nat) (s : Resize.Site) : (observe a d s).Valid a d := by
  simp only [observe]
  repeat' split
  all_goals simp [Budget.Valid,Words.movable] <;> omega

theorem valid (a d : Nat) (ss : List Resize.Site) : (collect a d ss).Valid a d := by
  induction ss with
  | nil => exact initial a d
  | cons s ss ih => exact merge_valid (valid_site a d s) ih

theorem Budget.Valid.clipped (ok : p.Valid a d) : (p.compact d).Valid a d := by
  obtain ⟨hw,hd,fixed,move⟩ := ok
  refine ⟨hw,hd,fixed,fun h => move ?_⟩
  cases eq : p.words <;> simp [Budget.compact,Words.compact,Words.movable,eq] at h ⊢
  all_goals grind [Words.movable]

theorem fixed_lower (off : p.movable = false) (ok : p.Fits a d b k) :
    p.base d ≤ k := by
  cases eq : p.words <;> cases flag : p.fixed <;>
    simp [Budget.movable,Budget.base,Words.movable,Budget.Fits,Words.Fits,flag,eq] at off ok ⊢ <;> omega

theorem down (ok : p.Valid a d) (left : p.window ≤ b) (right : b ≤ a) :
    p.base d ≤ d ∧ p.Fits a d b (p.base d) := by
  obtain ⟨_,seed,fixed,_⟩ := ok
  have pin : p.fixed = true → b = a := fun h => by have := fixed h;omega
  cases eq : p.words <;>
    simp [Budget.base,Budget.Fits,Words.Fits,eq,left,seed,Nat.sub_eq_zero_of_le right] <;> exact pin

end RCompress.Brotli.Retention
