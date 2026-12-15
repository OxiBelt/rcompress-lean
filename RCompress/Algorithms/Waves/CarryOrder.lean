import RCompress.Algorithms.Waves.DirectCarry

namespace RCompress.LZ.Wave.Direct

/-- A lexicographic comparison of already charged issues, then
    occupied lanes. It is a property of future issue counts. -/
def Better (a b : Carry) := a.issued < b.issued ∨
  (a.issued = b.issued ∧ a.used ≤ b.used)

instance (a b : Carry) : Decidable (Better a b) := by unfold Better;infer_instance

def bump (a : Carry) : Carry := ⟨a.issued+1,a.used⟩

variable {a b c : Carry} {w i j : Nat}

theorem Better.refl (a : Carry) : Better a a := .inr ⟨rfl,Nat.le_refl _⟩

theorem Better.trans (left : Better a b) (right : Better b c) : Better a c := by
  unfold Better at *;omega

theorem Better.cost (le : Better a b) : a.issued ≤ b.issued := by unfold Better at le;omega

/-- The dominating state also tolerates weakly larger next
    capacities. This permits comparisons of distinct spellings. -/
theorem Better.offer (le : Better a b) (more : j ≤ i) :
    Better (Direct.offer a i) (Direct.offer b j) := by
  simp only [Better,Direct.offer] at *
  split <;> split <;> dsimp only <;> omega

theorem Better.scan (le : Better a b) (w : Nat) (xs : List Op) :
    Better (Direct.scan w a xs) (Direct.scan w b xs) := by
  induction xs generalizing a b with
  | nil => exact le
  | cons x xs ih => exact ih (le.offer (Nat.le_refl (capacity w x)))

theorem raised (w : Nat) (a : Carry) (xs : List Op) :
    scan w (bump a) xs = bump (scan w a xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have eq : put w (bump a) x = bump (put w a x) := by
      by_cases e : a.used < capacity w x <;> simp [put,offer,bump,e]
    rw [scan,scan,List.foldl_cons,List.foldl_cons,eq,← scan,← scan,ih]

theorem gap (tie : a.issued = b.issued) (small : a.used ≤ b.used) (w : Nat) (xs : List Op) :
    (scan w a xs).issued ≤ (scan w b xs).issued ∧
    (scan w b xs).issued ≤ (scan w a xs).issued+1 := by
  have one : Better a b := .inr ⟨tie,small⟩
  have two : Better b (bump a) := .inl (by rw [bump];dsimp only;omega)
  have upper := (two.scan w xs).cost
  rw [raised] at upper
  exact ⟨(one.scan w xs).cost,upper⟩

theorem grows (a : Carry) (w : Nat) (xs : List Op) :
    a.issued ≤ (scan w a xs).issued := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    apply Nat.le_trans _ (ih (put w a x))
    rw [put,offer];split <;> dsimp only <;> omega

theorem free {xs : List Op} (same : (scan w a xs).issued = a.issued) :
    (scan w a xs).used = a.used + xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change (scan w (put w a x) xs).issued = _ at same
    change (scan w (put w a x) xs).used = _
    have le := grows (put w a x) w xs
    rw [put,offer] at le same ⊢
    by_cases yes : a.used < capacity w x
    · rw [ite_eq_left yes] at same ⊢
      have h := ih (a := ⟨a.issued,a.used+1⟩) same
      rw [h,List.length_cons]
      dsimp only;omega
    · rw [ite_eq_right yes] at same le
      dsimp only at le;omega

end RCompress.LZ.Wave.Direct

namespace RCompress.LZ.Wave.Direct

def testWord (n : Nat) := List.replicate n (Op.byte 0)

variable {a b : Carry} {w n : Nat}

theorem zeroCost (le : b.used+n ≤ w) :
    scan w b (testWord n) = ⟨b.issued,b.used+n⟩ := by
  have ok : Fits w b.used (testWord n) := by
    rw [lanes]
    intro i x hit
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    rw [testWord,List.length_replicate] at lt
    rw [testWord,List.getElem?_replicate_of_lt lt] at hit
    cases hit
    change b.used+i < w;omega
  rw [fits ok,testWord,List.length_replicate]

theorem forced (young : 0 < a.used) (ready : a.used ≤ w) (long : w < a.used+n) :
    a.issued < (scan w a (testWord n)).issued := by
  have wide := Nat.lt_of_lt_of_le young ready
  have ok : Active w (testWord n) := by
    intro x mem
    rw [(List.mem_replicate.mp mem).2]
    exact wide
  have high := (bounded ok a young ready).2
  have low := grows a w (testWord n)
  by_cases eq : (scan w a (testWord n)).issued = a.issued
  · rw [free eq,testWord,List.length_replicate] at high;omega
  · omega

theorem witness (tie : a.issued = b.issued) (difference : b.used < a.used)
    (room : a.used ≤ w) :
    let xs := testWord (w-b.used)
    (scan w a xs).issued = (scan w b xs).issued + 1 := by
  have one := forced (Nat.lt_of_le_of_lt (Nat.zero_le _) difference) room
    (show w < a.used+(w-b.used) by omega)
  have high := (gap tie.symm (Nat.le_of_lt difference) w (testWord (w-b.used))).2
  have zero := zeroCost (b := b) (by omega : b.used+(w-b.used) ≤ w)
  dsimp only
  rw [zero] at high ⊢
  dsimp only at high ⊢
  omega

theorem distinguish (room : a.used ≤ w) :
    Better a b ↔ ∀ n, n ≤ w → (scan w a (testWord n)).issued ≤ (scan w b (testWord n)).issued := by
  constructor
  · intro le n _
    exact (le.scan w _).cost
  · intro tests
    have le : a.issued ≤ b.issued := tests 0 (Nat.zero_le _)
    by_cases diff : a.issued < b.issued
    · exact .inl diff
    · have tie := Nat.le_antisymm le (Nat.le_of_not_gt diff)
      refine .inr ⟨tie,Nat.le_of_not_gt fun h => ?_⟩
      have wrong := tests _ (Nat.sub_le w b.used)
      rw [witness tie h room] at wrong
      omega

theorem order_iff (room : a.used ≤ w) :
    Better a b ↔ ∀ xs, (scan w a xs).issued ≤ (scan w b xs).issued := by
  constructor
  · exact fun h xs => (h.scan w xs).cost
  · exact fun h => (distinguish room).mpr (fun n _ => h _)

end RCompress.LZ.Wave.Direct
