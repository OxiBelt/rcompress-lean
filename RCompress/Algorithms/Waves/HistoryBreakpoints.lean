import RCompress.Algorithms.Waves.HistoryEvents

namespace RCompress.LZ.Wave.Rebase.Bounds
open Shortcut

theorem perDistance (w n d : Nat) : need w n d ≤ d + (w-1) := by
  rw [need]
  split
  · exact Nat.zero_le _
  next =>
    by_cases pos : 0 < d
    · have := (direct_bound pos (min w n-1)).2
      omega
    · rw [seedDistance,show d = 0 by omega,Nat.mul_zero];omega

theorem span (w c stop : Nat) (ts : List Token) :
    (band w c stop ts).1 ≤ required ts + (w-1) := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    cases t with
    | lit => exact ih
    | copy d n =>
      have := perDistance w n d
      simp only [band,anchor,required];omega

def ceilingFor (w : Nat) (ts : List Token) :=
  min (max (required ts) (2*w-2)) (required ts + (w-1))

variable {p : Limits} {h out : Bytes} {ts : List Token} {w c hi : Nat}

theorem ceiling_le (valid : Expands p h ts out) (hit : c ∈ keys w hi ts) :
    c ≤ ceilingFor w ts := by
  have eq := ((keys_iff valid).mp hit).2.2
  exact Nat.le_trans (Nat.le_of_eq eq.symm) (Nat.le_min.mpr ⟨limit ..,span ..⟩)

theorem count (valid : Expands p h ts out) (w hi : Nat) :
    (keys w hi ts).length ≤ min (max w 1) (hi+1-required ts) := by
  have ordered : (keys w hi ts).Nodup :=
    (sorted ..).imp (fun h => Nat.ne_of_lt h)
  let k := min (max w 1) (hi+1-required ts)
  have sub : keys w hi ts ⊆ List.range' (required ts) k := by
    intro i hit
    have ⟨l,u,eq⟩ := (keys_iff valid).mp hit
    have small := Nat.le_trans (Nat.le_of_eq eq.symm) (span ..)
    rw [List.mem_range'_1]
    dsimp only [k];omega
  exact Nat.le_trans (ordered.length_le_of_subset sub) (Nat.le_of_eq List.length_range')

theorem run (w : Nat) :
    Expands ⟨max w 1,1,max w 1⟩ [42] [.copy 1 (max w 1)]
      (periodic [42] 1 (max w 1)) := by
  refine expands_cons.mpr ⟨_,[],?_,.nil _,(List.append_nil _).symm⟩
  exact ⟨⟨Nat.le_max_right ..,Nat.le_max_right ..,Nat.le_max_right ..,Nat.le_refl _⟩,periodic_length,
    periodic_spec (by decide) (by decide)⟩

theorem sharp (w hi : Nat) :
    (keys w hi [.copy 1 (max w 1)]).length = min (max w 1) hi := by
  have cap := count (run w) w hi
  have req : required [.copy 1 (max w 1)] = 1 := rfl
  rw [req,Nat.add_sub_cancel] at cap
  refine Nat.le_antisymm cap ?_
  have sub : List.range' 1 (min (max w 1) hi) ⊆ keys w hi [.copy 1 (max w 1)] := by
    intro i hit
    obtain ⟨lower,upper⟩ := List.mem_range'_1.mp hit
    rw [keys_iff (run w),req,band,band]
    simp only [index (by decide : 0 < 1) lower,classes,Nat.div_one,Nat.mul_one]
    omega
  have size := (List.nodup_range' 1).length_le_of_subset sub
  rwa [List.length_range'] at size

end RCompress.LZ.Wave.Rebase.Bounds
