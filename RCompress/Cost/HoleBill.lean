import RCompress.Cost.TrainRegret
import RCompress.Cost.UniformOptimum

namespace RCompress.Brotli.Write.Hole
open PrefixCode Run Wire

def events : List Nat := [1,2,3,4,5,5]
def covered (ws : List Nat) := ∀ i ∈ events, 0 < width ws i
def volume (ws : List Nat) (i : Nat) := Brotli.cost 15 (width ws i)

variable {ws : List Nat} {d i : Nat}

theorem dual (pos : 0 < d) :
    16384 ≤ 4096*d + Brotli.cost 15 d ∧ 24576 ≤ 8192*d + Brotli.cost 15 d ∧
    (d ≤ 2 → 8192 ≤ Brotli.cost 15 d) := by
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d ≥ 4 by omega) with rfl|rfl|rfl|n
  · decide
  · decide
  · decide
  · omega

theorem occupied (ws : List Nat) (n : Nat) :
    ((List.range n).map (volume ws)).sum ≤ mass 15 ws := by
  induction n generalizing ws with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    cases ws with
    | nil =>
      have empty (k : Nat) : volume [] k = 0 := rfl
      simp [Function.comp_def,empty,List.map_const']
    | cons w ws =>
      have eq : volume (w::ws) ∘ Nat.succ = volume ws := by
        funext i;simp [volume,width]
      rw [eq]
      exact Nat.add_le_add_left (ih ws) _

theorem event_length : bill ws events =
    width ws 1+width ws 2+width ws 3+width ws 4+2*width ws 5 := by
  simp [bill,events];omega

theorem lower (live : covered ws) (full : mass 15 ws = 32768) :
    14 ≤ bill ws events ∧ (0 < width ws 0 → 15 ≤ bill ws events) ∧
    (∃ i ∈ events, 3 ≤ width ws i) ∧
    ((∀ i ∈ events, 3 ≤ width ws i) → 18 ≤ bill ws events) := by
  have first := dual (live 1 (by decide))
  have second := dual (live 2 (by decide))
  have third := dual (live 3 (by decide))
  have fourth := dual (live 4 (by decide))
  have fifth := dual (live 5 (by decide))
  have cap := occupied ws 6
  rw [full,show List.range 6 = [0,1,2,3,4,5] by rfl] at cap
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,volume] at cap
  rw [event_length]
  refine ⟨by omega,?_,?_,?_⟩
  · intro pos
    have hi : 0 < Brotli.cost 15 (width ws 0) := by
      rw [Brotli.cost,ite_eq_right (Nat.ne_of_gt pos)];exact Nat.two_pow_pos _
    omega
  · simp [events];omega
  · simp [events];omega

end RCompress.Brotli.Write.Hole
