import RCompress.Algorithms.Waves.ReverseCarry

namespace RCompress.LZ.Wave.Direct.Back

def Better (a b : Back) :=
  a.price < b.price ∨ (a.price = b.price ∧ b.room ≤ a.room)

instance (a b : Back) : Decidable (Better a b) := by unfold Better;infer_instance

variable {w : Nat} {x y z : Back}

theorem Better.refl (x : Back) : Better x x := .inr ⟨rfl,Nat.le_refl _⟩

theorem Better.trans (a : Better x y) (b : Better y z) : Better x z := by
  unfold Better at *;omega

theorem Better.eq (a : Better x y) (b : Better y x) : x = y := by
  cases x;cases y
  simp only [Better] at a b
  congr <;> omega

theorem Better.price (le : Better x y) : x.price ≤ y.price := by
  unfold Better at le;omega

theorem Better.compare (le : Better x y) (a : Carry) : x.value a ≤ y.value a := by
  unfold Better at le
  rw [value,value];split <;> split <;> omega

theorem exact (a : Good w x) (b : Good w y) :
    Better x y ↔ ∀ o, 0 < o → o ≤ w → x.value ⟨0,o⟩ ≤ y.value ⟨0,o⟩ := by
  refine ⟨fun h _ _ _ => h.compare _,?_⟩
  intro all
  have closed := all w (by have := a.1;omega) (Nat.le_refl _)
  change x.value (start w) ≤ y.value (start w) at closed
  rw [value_start a,value_start b] at closed
  by_cases pay : x.price < y.price
  · exact .inl pay
  right
  have eq := Nat.le_antisymm closed (Nat.le_of_not_gt pay)
  refine ⟨eq,Nat.le_of_not_gt fun loss => ?_⟩
  have pos : 0 < y.room := by omega
  have no := all y.room pos (Nat.le_of_lt b.1)
  have := b.2
  simp only [value,ite_eq_right (Nat.not_le_of_gt loss),ite_eq_left (Nat.le_refl y.room)] at no
  omega

theorem unique (a : Good w x) (b : Good w y)
    (same : ∀ o, 0 < o → o ≤ w → x.value ⟨0,o⟩ = y.value ⟨0,o⟩) : x = y :=
  Better.eq ((exact a b).mpr (fun i p q => Nat.le_of_eq (same i p q)))
    ((exact b a).mpr (fun i p q => Nat.le_of_eq (same i p q).symm))

end RCompress.LZ.Wave.Direct.Back

namespace RCompress.LZ.Wave.Direct.Back

variable {w k : Nat} {x y : Back}

theorem Better.prepend (le : Better x y) (one : Good w x) (two : Good w y)
    (fit : k ≤ w) : Better (insert k x) (insert k y) := by
  rw [exact (next one fit) (next two fit)]
  intro i live _
  rw [step one live,step two live]
  exact le.compare _

theorem witness {r : Nat} (lt : r < w) (n : Nat) :
    summarize w (.back (r+1) :: List.replicate n (.back 1)) = ⟨n+1,r⟩ := by
  have tail : summarize w (List.replicate n (.back 1)) = ⟨n,0⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,summarize,List.foldr_cons,← summarize,ih,capacity,
        Nat.min_eq_right (by omega)]
      rfl
  rw [summarize,List.foldr_cons,← summarize,tail,capacity,Nat.min_eq_right lt]
  rfl

theorem erased :
    let a := summarize 4 [.back 1]
    let b := summarize 4 [.back 4]
    a.price = b.price ∧
      (insert 4 a).price = (insert 4 b).price+1 ∧
      execute [42,42,42,42] [.back 1] = execute [42,42,42,42] [.back 4] := by decide +kernel

end RCompress.LZ.Wave.Direct.Back
