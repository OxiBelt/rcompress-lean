import Init

namespace RCompress.Brotli.Retention

/-- Classify all static references by the available extra output
    beyond the old cap at their resolved positions. -/
inductive Words where
  | absent
  | one (slack : Nat)
  | varied (least : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Words

def Fits (growth cut : Nat) : Words → Prop
  | .absent => True
  | .one n => min growth n = cut
  | .varied n => growth ≤ n ∧ growth = cut

instance (growth cut : Nat) (x : Words) : Decidable (x.Fits growth cut) := by
  cases x <;> unfold Fits <;> infer_instance

def join : Words → Words → Words
  | .absent,y => y
  | x,.absent => x
  | .one a,.one b => if a = b then .one a else .varied (min a b)
  | .one a,.varied b | .varied a,.one b | .varied a,.varied b => .varied (min a b)

theorem conjunction (x y : Words) (g cut : Nat) :
    (x.join y).Fits g cut ↔ x.Fits g cut ∧ y.Fits g cut := by
  cases x <;> cases y <;> simp only [join]
  all_goals try split
  all_goals simp only [Fits,true_and,and_true] <;> omega

theorem ext {x y : Words}
    (same : ∀ g k, x.Fits g k ↔ y.Fits g k) : x = y := by
  cases x <;> cases y <;> simp only [Fits,true_iff,iff_true] at same
  all_goals try rfl
  all_goals try
    have h := same 0 1
    omega
  all_goals
    rename_i a b
    have left := same (a+1) a
    have right := same (b+1) b
    have low := same a a
    have high := same b b
    first | congr 1 <;> omega | omega

theorem assoc (x y z : Words) :
    (x.join y).join z = x.join (y.join z) := by
  apply ext
  intro g k
  simp only [conjunction,and_assoc]

theorem comm (x y : Words) : x.join y = y.join x := by
  apply ext
  intro g k
  rw [conjunction,conjunction,and_comm]

theorem same (x : Words) : x.join x = x := by
  apply ext
  intro g k
  rw [conjunction,and_self]

end Words
end RCompress.Brotli.Retention
