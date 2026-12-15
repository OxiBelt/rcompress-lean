import RCompress.Algorithms.Waves.StageGroups

namespace RCompress.LZ.Wave.Uniform
open Profile

/-- The whole Pareto set as prices. Build descriptors lazily by stage
    total using groups only after choosing an operating point. -/
def spectrum (r n : Nat) :=
  (List.range (Profile.budget r n+1)).map fun s => (lower r n s,s)

variable {r n s : Nat} {p : Price}

theorem withinBudget (ok : total.Efficient (menu r) (run n) p) :
    p.2 ≤ Profile.budget r n := by
  have h := Profile.cap (copied n (h := [0]) (d := 1) (by decide) (by decide))
    (r := r) (x := p) (total.optimal.mpr ok)
  rwa [List.length_replicate] at h

theorem optimal (fit : s ≤ Profile.budget r n) :
    total.Efficient (menu r) (run n) (lower r n s,s) := by
  refine ⟨achieved fit,?_⟩
  intro q attained noWorse
  have le := bound attained
  change q.1 ≤ lower r n s ∧ q.2 ≤ s at noWorse
  by_cases same : q.2 = s
  · rw [same] at le
    exact Prod.ext (Nat.le_antisymm noWorse.1 le) same
  · have := strict (s := q.2) (by omega) fit
    omega

theorem exact_iff : total.Efficient (menu r) (run n) p ↔
    p.2 ≤ Profile.budget r n ∧ p.1 = lower r n p.2 := by
  constructor
  · intro ok
    have cap := withinBudget ok
    have low := bound ok.1
    have same := ok.2 _ (achieved cap) ⟨low,Nat.le_refl _⟩
    exact ⟨cap,congrArg Prod.fst same.symm⟩
  · rintro ⟨cap,eq⟩
    obtain ⟨u,s⟩ := p
    change u = lower r n s at eq
    subst u;exact optimal cap

theorem prices : p ∈ spectrum r n ↔ p ∈ profile total r (run n) := by
  rw [spectrum,List.mem_map,profile,total.optimal,exact_iff]
  constructor
  · rintro ⟨u,h,rfl⟩
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp h),rfl⟩
  · rintro ⟨cap,eq⟩
    exact ⟨p.2,List.mem_range.mpr (Nat.lt_succ_of_le cap),Prod.ext eq.symm rfl⟩

theorem sharp (r n : Nat) :
    (profile total r (run n)).length = Profile.budget r n+1 := by
  have ok := Profile.room (copied n (h := [0]) (d := 1) (by decide) (by decide)) r
  rw [List.length_replicate] at ok
  refine Nat.le_antisymm ok ?_
  have sub : List.range (Profile.budget r n+1) ⊆
      (profile total r (run n)).map Prod.snd := by
    intro s hit
    exact List.mem_map.mpr ⟨_,total.optimal.mpr (optimal (Nat.le_of_lt_succ
      (List.mem_range.mp hit))),rfl⟩
  have le := List.nodup_range.length_le_of_subset sub
  rwa [List.length_range,List.length_map] at le

end RCompress.LZ.Wave.Uniform

namespace RCompress.LZ.Wave.Uniform
open Profile

def request (r n limit : Nat) := groups r n (min limit (Profile.budget r n))

theorem constrained (r n limit : Nat) :
    let gs := request r n limit
    Schedule (menu r) (run n) (openGroups gs) ∧
    costGroups gs = total.score (openGroups gs) ∧
    (costGroups gs).2 ≤ limit ∧
    ∀ p, total.Attained (menu r) (run n) p → p.2 ≤ limit → (costGroups gs).1 ≤ p.1 := by
  let s := min limit (Profile.budget r n)
  have le : s ≤ Profile.budget r n := Nat.min_le_right ..
  dsimp only [request]
  rw [(compact ..).2,(correct le).2]
  refine ⟨(constructed le).1,(constructed le).2.symm,Nat.min_le_left ..,?_⟩
  intro p ok under
  have h := bound ok
  change lower r n s ≤ p.1
  by_cases short : p.2 < s
  · have := strict short le
    omega
  · by_cases eq : s = p.2
    · rw [eq];exact h
    · have done : s = Profile.budget r n := by unfold s at *;omega
      rw [done,shut]
      rw [lower] at h
      omega

end RCompress.LZ.Wave.Uniform
