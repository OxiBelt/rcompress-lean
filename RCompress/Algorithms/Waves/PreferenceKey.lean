import RCompress.Algorithms.Waves.PreorderPruning

namespace RCompress.LZ.Wave.Preference
variable {α : Type} {g : Preference α}

/-- Comparable inputs must share an address. Unrelated inputs can
    collide because the full preference test still runs locally. -/
structure Key (g : Preference α) where
  code : α → UInt64
  compatible : ∀ {x y}, g.le x y → code x = code y

namespace Key

def constant (g : Preference α) : Key g := ⟨fun _ => 0,fun _ => rfl⟩

variable (k : Key g)

def slice (i : UInt64) (xs : List α) := xs.filter (fun x => k.code x == i)

theorem mem {x : α} {i : UInt64} {xs : List α} :
    x ∈ k.slice i xs ↔ x ∈ xs ∧ k.code x = i := by simp [slice]

theorem slice_cons (i : UInt64) (x : α) (xs : List α) :
    k.slice i (x::xs) = if k.code x = i then x::k.slice i xs else k.slice i xs := by
  simp only [slice,List.filter_cons,beq_iff_eq]

theorem incompatible {x y : α} (diff : k.code x ≠ k.code y) :
    g.apart x y :=
  ⟨fun h => diff (k.compatible h),fun h => diff (k.compatible h).symm⟩

theorem put (i : UInt64) (x : α) (xs : List α) :
    k.slice i (g.put x xs) =
      if k.code x = i then g.put x (k.slice i xs) else k.slice i xs := by
  induction xs with
  | nil => rw [Preference.put,slice_cons];split <;> rfl
  | cons y ys ih =>
    rw [Preference.put]
    by_cases same : k.code x = k.code y
    · by_cases yes : k.code y = i
      · rw [slice_cons,ite_eq_left yes,ite_eq_left (same.trans yes),Preference.put]
        split
        · rw [slice_cons,ite_eq_left yes]
        · split
          · rw [ih,ite_eq_left (same.trans yes)]
          · rw [slice_cons,ite_eq_left yes,ih,ite_eq_left (same.trans yes)]
      · rw [slice_cons,ite_eq_right yes,ite_eq_right (fun h => yes (same.symm.trans h))]
        split
        · rw [slice_cons,ite_eq_right yes]
        · split
          · rw [ih,ite_eq_right (fun h => yes (same.symm.trans h))]
          · rw [slice_cons,ite_eq_right yes,ih,ite_eq_right (fun h => yes (same.symm.trans h))]
    · have ⟨a,b⟩ := k.incompatible same
      have noX := mt (g.yes ..).mp a
      have noY := mt (g.yes ..).mp b
      rw [ite_eq_right noY,ite_eq_right noX,slice_cons,slice_cons,ih]
      by_cases yes : k.code y = i
      · have no : k.code x ≠ i := fun h => same (h.trans yes.symm)
        simp [no,yes]
      · simp [yes]

end Key
end RCompress.LZ.Wave.Preference

namespace RCompress.LZ.Wave.Preference.Demo

structure Item where
  group : Nat
  score : Nat
  source : Nat
  deriving DecidableEq, BEq, Repr

def order : Preference Item where
  le x y := x.group = y.group ∧ x.score ≤ y.score
  dec := fun _ _ => inferInstance
  refl _ := ⟨rfl,Nat.le_refl _⟩
  trans := fun x y => ⟨x.1.trans y.1,Nat.le_trans x.2 y.2⟩

def key (m : Nat) : Key order where
  code x := UInt64.ofNat (x.group%m)
  compatible := by
    intro x y le
    simp [show x.group = y.group from le.1]

def sample (n groups seed : Nat) :=
  (List.range n).map fun i =>
    Item.mk ((13*i+seed*(i+1))%groups) ((seed+3*i+i*i)%7) (i%19)

end RCompress.LZ.Wave.Preference.Demo
