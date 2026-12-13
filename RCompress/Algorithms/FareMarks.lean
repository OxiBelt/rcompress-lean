import RCompress.Algorithms.Shortcut
import RCompress.Algorithms.DynamicPaths

namespace RCompress.Fee

/-- Start at the largest code and carry the minimum back. For n+1
    elements return the suffix minimum and n+1 eligibility flags. -/
def mark (p : Nat → Nat) (start : Nat) : Nat → Nat × List Bool
  | 0 => (p start,[true])
  | n+1 =>
    let (tail,flags) := mark p (start+1) n
    let price := p start
    (min price tail,decide (price ≤ tail)::flags)

def Suffix (p : Nat → Nat) (i top : Nat) := ∀ j, i ≤ j → j ≤ top → p i ≤ p j

theorem mark_correct (p : Nat → Nat) (start n : Nat) :
    (∀ v, v ≤ (mark p start n).1 ↔ ∀ k, start ≤ k → k ≤ start+n → v ≤ p k) ∧
    (∀ i, i ≤ n → ((mark p start n).2[i]? = some true ↔ Suffix p (start+i) (start+n))) ∧
    (mark p start n).2.length = n+1 := by
  induction n generalizing start with
  | zero =>
    refine ⟨fun v => ⟨?_,fun h => h _ (Nat.le_refl _) (Nat.le_refl _)⟩,?_,rfl⟩
    · intro le k a b
      have : k = start := by omega
      subst k;exact le
    · intro i le
      have : i = 0 := by omega
      subst i
      exact ⟨fun _ k a b => by rw [show k = start+0 by omega];exact Nat.le_refl _,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨low,good,len⟩ := ih (start+1)
    rw [mark]
    dsimp only
    refine ⟨?_,?_,by rw [List.length_cons,len]⟩
    · intro v
      rw [Nat.le_min,low]
      constructor
      · rintro ⟨self,tail⟩ k a b
        by_cases eq : k = start
        · rwa [eq]
        exact tail _ (by omega) (by omega)
      · intro h
        exact ⟨h _ (Nat.le_refl _) (by omega),fun k a b => h _ (by omega) (by omega)⟩
    · intro i le
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero,Option.some.injEq,decide_eq_true_eq,low]
        constructor
        · intro h k a b
          by_cases eq : k = start
          · subst k;exact Nat.le_refl _
          exact h _ (by omega) (by omega)
        · intro h k a b;exact h _ (by omega) (by omega)
      | succ i =>
        rw [List.getElem?_cons_succ,good _ (by omega),show start+1+i = start+(i+1) by omega,
          show start+1+n = start+(n+1) by omega]

end RCompress.Fee

namespace RCompress.Deflate.Reprice
open LZ Wire

def bandFee (ds : Array Nat) (z i : Nat) :=
  code ds z i + (offsets[i]?.getD default).width

def flags (ds : Array Nat) (z : Nat) := (Fee.mark (bandFee ds z) 0 29).2.toArray

def readyAt (a : Array Bool) (d : Nat) := a[(Arithmetic.distance d).symbol]?.getD false

theorem marks (ds : Array Nat) (z : Nat) : (flags ds z).size = 30 := by
  simp [flags,(Fee.mark_correct _ _ _).2.2]

theorem fee_at (ds : Array Nat) (z : Nat) {d : Nat} (lo : 0 < d) (hi : d ≤ 32768) :
    fromDistance ds z d = bandFee ds z (Band.find d offsets) := by
  rw [fromDistance,Arithmetic.distance_eq lo hi];rfl

theorem live (ds : Array Nat) (z : Nat) {d : Nat} (lo : 0 < d) (hi : d ≤ 32768) :
    readyAt (flags ds z) d = true ↔
      Fee.Suffix (bandFee ds z) (Band.find d offsets) 29 := by
  rw [readyAt,flags,Arithmetic.distance_eq lo hi,List.getElem?_toArray]
  have le : Band.find d offsets ≤ 29 := Nat.le_of_lt_succ (distance_range lo hi)
  have iff := (Fee.mark_correct (bandFee ds z) 0 29).2.1 _ le
  rw [Nat.zero_add,Nat.zero_add] at iff
  rw [← iff]
  change ((Fee.mark (bandFee ds z) 0 29).2[Band.find d offsets]?).getD false = true ↔ _
  cases (Fee.mark (bandFee ds z) 0 29).2[Band.find d offsets]? <;> simp

theorem certified (ds : Array Nat) (z : Nat) :
    Graph.SuffixCheap 32768 (fromDistance ds z) (readyAt (flags ds z)) := by
  intro d e yes lo le hi
  have hd := Nat.le_trans le hi
  have he := Nat.lt_of_lt_of_le lo le
  rw [fee_at _ _ lo hd,fee_at _ _ he hi]
  exact ((live _ _ lo hd).mp yes) _ (Band.find_mono _ le)
    (Nat.le_of_lt_succ (distance_range he hi))

end RCompress.Deflate.Reprice
