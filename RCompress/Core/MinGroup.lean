import Init

namespace RCompress.RMQ

abbrev Values := Nat → Nat

structure Hit where
  index : Nat
  value : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def point (f : Values) (i : Nat) : Hit := ⟨i,f i⟩

def join (a b : Hit) := if a.value ≤ b.value then a else b

theorem assoc (a b c : Hit) : join (join a b) c = join a (join b c) := by
  grind [join]

/-- Nonempty interval [i,i+n], biased to the smaller index. -/
def best (f : Values) (i : Nat) : Nat → Hit
  | 0 => point f i
  | n+1 => join (point f i) (best f (i+1) n)

theorem concat (f : Values) (i m n : Nat) :
    best f i (m+1+n) = join (best f i m) (best f (i+m+1) n) := by
  induction m generalizing i with
  | zero => rw [show 0+1+n = n+1 by omega,best,best,Nat.add_zero]
  | succ m ih =>
    rw [show m+1+1+n = m+1+n+1 by omega,best,ih,best,assoc]
    rw [show i+1+m+1 = i+(m+1)+1 by omega]

theorem valid (f : Values) (i n : Nat) :
    let h := best f i n
    i ≤ h.index ∧ h.index ≤ i+n ∧ h.value = f h.index ∧
      ∀ j, i ≤ j → j ≤ i+n → h.value ≤ f j ∧ (h.value = f j → h.index ≤ j) := by
  induction n generalizing i with
  | zero =>
    simp only [best,point,Nat.add_zero,Nat.le_refl,true_and]
    intro j a b;rw [show j = i by omega];simp
  | succ n ih =>
    obtain ⟨lo,hi,e,small⟩ := ih (i+1)
    rw [best,join]
    split
    next win =>
      dsimp only [point] at win ⊢
      refine ⟨by omega,by omega,rfl,?_⟩
      intro j a b
      by_cases h : j = i
      · subst j;exact ⟨Nat.le_refl _,fun _ => a⟩
      exact ⟨Nat.le_trans win (small j (by omega) (by omega)).1,fun _ => a⟩
    next lose =>
      dsimp only [point] at lose
      refine ⟨by omega,by omega,e,?_⟩
      intro j a b
      by_cases h : j = i
      · subst j;omega
      exact small _ (by omega) (by omega)

theorem congr_best {f g : Values} {i n : Nat}
    (same : ∀ j, i ≤ j → j ≤ i+n → f j = g j) :
    best f i n = best g i n := by
  induction n generalizing i with
  | zero => simp [best,point,same i (by omega) (by omega)]
  | succ n ih =>
    rw [best,best,ih (i := i+1) (fun j a b => same j (by omega) (by omega))]
    simp [point,same i (by omega) (by omega)]

end RCompress.RMQ
