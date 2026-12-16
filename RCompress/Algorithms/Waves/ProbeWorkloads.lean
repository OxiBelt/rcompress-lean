import RCompress.Algorithms.Waves.ProbePenalty

namespace RCompress.LZ.Wave.Joint.Probe.Normal
variable {n : Nat} {qs : List (Key n)}

def collect (f : Input n → Nat) : List (Input n) → Nat × Nat
  | [] => (0,0)
  | x::xs =>
    let p := collect f xs
    (max (f x) p.1,f x+p.2)

def profile (xs : List (Input n)) (qs : List (Key n)) :=
  collect (fun x => rank x qs) xs

def liftScore (h a : Nat) (xs : List (Input n)) (p : Nat × Nat) :=
  let fixed := collect (residual h a) xs
  (max fixed.1 (p.1*a),fixed.2+p.2*a)

theorem monotone (h a : Nat) (xs : List (Input n)) {p q : Nat × Nat} (le : Under p q) :
    Under (liftScore h a xs p) (liftScore h a xs q) := by
  have e := Nat.mul_le_mul_right a le.1
  exact ⟨by simp only [liftScore];omega,Nat.add_le_add_left (Nat.mul_le_mul_right a le.2) _⟩

theorem price (h a : Nat) (order : qs.Perm (edges n)) (xs : List (Input n)) :
    Oracle.score h a (Tree.scan qs) xs = liftScore h a xs (profile (xs.filter relevant) qs) := by
  induction xs with
  | nil => simp [Oracle.score,liftScore,profile,collect]
  | cons x xs ih =>
    rw [Oracle.score,ih,agrees_cost h a order x]
    by_cases active : relevant x
    · simp only [List.filter_cons_of_pos active,penalty,ite_eq_left active,profile,liftScore,
        collect,disjoint h a x active,Nat.add_mul,← Nat.mul_max_mul_right]
      apply Prod.ext <;> dsimp only <;> omega
    · simp only [List.filter_cons_of_neg active,penalty,ite_eq_right active,liftScore,collect]
      apply Prod.ext <;> dsimp only <;> omega

theorem cover (h a : Nat) (xs : List (Input n)) {ls : List (Key n)}
    (left : qs.Perm (edges n)) (right : ls.Perm (edges n))
    (better : Under (profile (xs.filter relevant) qs) (profile (xs.filter relevant) ls)) :
    Under (Oracle.score h a (Tree.scan qs) xs) (Oracle.score h a (Tree.scan ls) xs) := by
  rw [price h a left,price h a right]
  exact monotone h a xs better

end RCompress.LZ.Wave.Joint.Probe.Normal
