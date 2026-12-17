import RCompress.Formats.Container.Profiles.PermanentRefusal

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

def probes (p : Profile) (z : LayoutState) : List Located → Nat
  | [] => 0
  | a::xs =>
    let q := LayoutState.step p z a
    if q.dead then 0 else 1 + probes p q xs

def sharedProbes (z : Monitor) : List Located → Nat
  | [] => 0
  | a::xs =>
    let q := z.update a
    if blocked q then 0 else 1 + sharedProbes q xs

theorem halted (p : Profile) {s : LayoutState} (dead : s.dead) (xs : List Located) :
    probes p s xs = 0 := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    rw [probes]
    exact ite_eq_left (LayoutState.irreversible _ _ _ dead)

theorem maximum (m : Monitor) (xs : List Located) :
    sharedProbes m xs =
    max (probes relaxed (m.read relaxed) xs) (probes other (m.read other) xs) := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih =>
    simp only [sharedProbes,probes,← dispatch,blocked,ih]
    by_cases l : (m.update a |>.read relaxed).dead
    · by_cases r : (m.update a |>.read other).dead
      · simp [l,r]
      · simp [l,r,halted relaxed l]
    · by_cases r : (m.update a |>.read other).dead
      · simp [l,r,halted other r]
      · simp [l,r]

theorem lastReach (m : Monitor) (xs : List Located) (k : Nat) :
    min k (sharedProbes m xs) =
      max (min k (probes relaxed (m.read relaxed) xs))
        (min k (probes other (m.read other) xs)) := by rw [maximum];omega

theorem bounded (m : Monitor) (xs : List Located) :
    sharedProbes m xs ≤ xs.length := by
  induction xs generalizing m with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := ih (m.update x)
    rw [sharedProbes,List.length_cons]
    split <;> omega

end RCompress.Container.Profiles
