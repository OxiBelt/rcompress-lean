import RCompress.Formats.Zstd.Reverse.PackedRepeatKeys

namespace RCompress.Zstd.Backward
open LZ

def Kinded (q : Cube) : Link → Prop
  | .same => True
  | .firstPair => q.first.isSome ∧ q.first ≠ q.second
  | .lastPair => q.second.isSome ∧ q.second ≠ q.third
  | .minus => q.third.isSome

instance (q : Cube) (k : Link) : Decidable (Kinded q k) := by
  cases k <;> unfold Kinded <;> infer_instance

def Generated (x : Packed) := ∀ q k, x = some (q,k) → Kinded q k

theorem normalized (q : Cube) (k : Link)
    (first : k = .firstPair → q.first.isSome)
    (second : k = .lastPair → q.second.isSome)
    (third : k = .minus → q.third.isSome) :
    Kinded q (normalize q k) := by
  rw [normalize]
  split
  · trivial
  next different =>
    cases k with
    | same => trivial
    | firstPair =>
      refine ⟨first rfl,fun eq => different ?_⟩
      cases q;simp [derive] at eq ⊢;exact ⟨eq.symm,eq⟩
    | lastPair =>
      refine ⟨second rfl,fun eq => different ?_⟩
      cases q;simp [derive] at eq ⊢;exact ⟨eq.symm,eq⟩
    | minus => exact third rfl

theorem classified {q : Need} {z : Cube} {d v : Nat}
    (hit : pull 1 d v q = some z) : Kinded z (normalize z (link v)) := by
  obtain ⟨m,tag,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨t,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  change m.pull d t = some z at eq
  unfold Move.pull at eq
  split at eq
  next =>
    by_cases a : v = 1
    · subst v;simp [select] at tag;subst m;cases eq
      exact normalized _ _ (fun _ => rfl) (by simp [link]) (by simp [link])
    by_cases b : v = 2
    · subst v;simp [select] at tag;subst m;cases eq
      exact normalized _ _ (by simp [link]) (fun _ => rfl) (by simp [link])
    by_cases c : v = 3
    · subst v;simp [select] at tag;subst m;cases eq
      exact normalized _ _ (by simp [link]) (by simp [link]) (fun _ => rfl)
    rw [show link v = .same by simp [link,a,b,c]]
    exact normalized _ _ (by simp) (by simp) (by simp)
  contradiction

theorem generated (x : Packed) (t : Token) (v : Nat) : Generated (advance t v x) := by
  intro q k result
  rw [advance] at result
  generalize h : earlier t v (expand x) = raw at result
  cases raw with
  | none => contradiction
  | some pair =>
    obtain ⟨z,a⟩ := pair
    cases result
    cases t with
    | lit b =>
      rw [earlier] at h
      split at h
      · obtain ⟨val,_,eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        exact normalized _ _ (by simp) (by simp) (by simp)
      · contradiction
    | copy d n =>
      obtain ⟨val,ok,eq⟩ := Option.map_eq_some_iff.mp h
      cases eq;exact classified ok

end RCompress.Zstd.Backward
