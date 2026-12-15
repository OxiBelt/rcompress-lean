import RCompress.Algorithms.Waves.StageEnvelope

namespace RCompress.LZ.Wave.Uniform
open Profile

def whole (r d : Nat) : Task := ⟨⟨2^r,d⟩,2^d⟩

def build (r n s : Nat) :=
  if s < Profile.budget r n then (fill r s (lower r n s)).map (whole r)
  else blocks r n

variable {r n s : Nat}

theorem allowed {d : Nat} (ok : d ≤ r) : Allows ⟨2^r,d⟩ (run (2^d)) := by
  simp only [Allows,run,List.length_replicate,uniform,Nat.mul_one]
  exact ⟨Nat.pow_pos (by decide),Nat.pow_le_pow_right (by decide) ok,Nat.le_refl _⟩

theorem emit {ds : List Nat} (ok : ∀ d ∈ ds, d ≤ r) :
    Schedule (menu r) (run (slots ds)) (ds.map (whole r)) := by
  induction ds with
  | nil => exact .nil
  | cons d ds ih =>
    obtain ⟨valid,more⟩ := List.forall_mem_cons.mp ok
    have full := Schedule.issue (options.mpr ⟨rfl,valid⟩) (allowed valid) (ih more)
    simp only [run,List.replicate_append_replicate,List.length_replicate] at full
    exact full

theorem cost (r : Nat) (ds : List Nat) :
    total.score (ds.map (whole r)) = (ds.length,ds.sum) := by
  rw [Profile.score,List.length_map,List.map_map]
  have eq : (fun t : Task => t.mode.stages) ∘ whole r = id := rfl
  rw [eq,List.map_id]

theorem feasible (cap : s ≤ Profile.budget r n) : s ≤ lower r n s * r :=
  Nat.le_trans (Nat.le_trans cap (possible r n))
    (Nat.mul_le_mul_right r (Nat.le_max_left ..))

theorem constructed (cap : s ≤ Profile.budget r n) :
    Schedule (menu r) (run n) (build r n s) ∧
    total.score (build r n s) = (lower r n s,s) := by
  rw [build]
  split
  next cheap =>
    obtain ⟨len,spent,ok,maximal⟩ := attained (feasible cap)
    have enough : lower r n s + bonus r s = n := by
      have := short cheap
      rw [price cheap];omega
    rw [enough] at maximal
    have witness := emit ok
    rw [maximal] at witness
    exact ⟨witness,by rw [cost,len,spent]⟩
  next full =>
    have eq : s = Profile.budget r n := by omega
    subst s
    have valid := Profile.layout r (copied n (h := [0]) (d := 1) (by decide) (by decide))
    rw [List.length_replicate] at valid
    exact ⟨valid,by rw [Profile.price,shut]⟩

theorem replay (cap : s ≤ Profile.budget r n) {h : Bytes} (pos : 0 < h.length) :
    perform (menu r) h (run n) (build r n s) = some (scalar h 1 n) :=
  (constructed cap).1.execute (copied n (by decide) pos)

theorem achieved (cap : s ≤ Profile.budget r n) :
    total.Attained (menu r) (run n) (lower r n s,s) :=
  ⟨_,(constructed cap).1,(constructed cap).2⟩

end RCompress.LZ.Wave.Uniform
