import RCompress.Prefix.SlotMinimum

namespace RCompress.PrefixCode.Dual

def weight (f depths : Nat → Nat) (xs : List Nat) :=
  (xs.map (fun i => f i * depths i)).sum

def mass (b : Nat) (depths : Nat → Nat) (xs : List Nat) :=
  (xs.map (fun i => slots b (depths i))).sum

def Required (ls xs : List Nat) := ∀ i ∈ xs, 0 < width ls i

variable {b price : Nat} {f target : Nat → Nat} {xs ls : List Nat}

theorem capacity (fit : Fits ls b) (once : xs.Nodup) (live : Required ls xs) :
    mass b (width ls) xs ≤ 2^b := by
  have limit := portion fit once (fun i h => width_pos (live i h))
  have eq : xs.map (fun i => scaledUnit b (width ls i)) =
      xs.map (fun i => slots b (width ls i)) :=
    List.map_congr_left fun i h => ite_eq_right (Nat.ne_of_gt (live i h))
  rwa [eq] at limit

theorem add (stable : ∀ i ∈ xs, Stable b price (f i) (target i))
    (fit : Fits ls b) (live : Required ls xs) :
    weight f target xs + price * mass b target xs ≤
      weight f (width ls) xs + price * mass b (width ls) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp stable
    obtain ⟨use,more⟩ := List.forall_mem_cons.mp live
    have first := minimum h use ((width_spec use).depth_le fit)
    have tail := ih rest more
    unfold tax at first
    simp only [weight,mass,List.map_cons,List.sum_cons,Nat.mul_add] at tail ⊢
    omega

/-- Weak duality also covers reference depths with excess Kraft mass. -/
theorem lower (stable : ∀ i ∈ xs, Stable b price (f i) (target i))
    (once : xs.Nodup) (fit : Fits ls b) (live : Required ls xs) :
    weight f target xs + price * mass b target xs ≤
      weight f (width ls) xs + price * 2^b :=
  Nat.le_trans (add stable fit live)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (capacity fit once live)) _)

end RCompress.PrefixCode.Dual
