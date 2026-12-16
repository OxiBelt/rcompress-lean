import RCompress.Formats.Deflate.Learned.LearnedAntichain
import RCompress.Formats.Deflate.Learned.DistanceHistory

namespace RCompress.Deflate.Learned.Skyline
open RCompress.Wire

def starting (w : Nat) := Extreme.distances.filter (fun d => d < w)

def within (i : Nat) := min (i+1) (14+extra i)

def baseCheck (b : Band) (j : Nat) :=
  decide (b.base ≤ 16384 →
    (starting (b.base+1)).length = within j ∧
    (starting (b.last+1)).length = within j ∧ within j ≤ 26)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem distances : offsets.zipIdx.all (fun p => baseCheck p.1 p.2) := by decide +kernel

theorem raising {u v : Nat} (le : u ≤ v) :
    (starting u).length ≤ (starting v).length := by
  have aux (xs : List Nat) :
      (xs.filter (fun i => i < u)).length ≤ (xs.filter (fun i => i < v)).length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons i xs ih =>
      by_cases a : i < u
      · simp [a,Nat.lt_of_lt_of_le a le,ih]
      · rw [List.filter_cons_of_neg (by simpa using a),List.filter_cons]
        split
        · rw [List.length_cons];omega
        · exact ih
  exact aux _

theorem near_size {w : Nat} (wide : 0 < w) (sat : w ≤ 16385) :
    (starting w).length = nearSlots w ∧ nearSlots w ≤ 26 := by
  by_cases tiny : w = 1
  · subst w;decide +kernel
  obtain ⟨b,hit,low,high,_⟩ := Band.locate (x := w-1) distances_valid (by omega) (by omega)
  have cert : (b,symbol (w-1)) ∈ offsets.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr hit
  have proof := List.all_eq_true.mp distances _ cert
  change baseCheck b (symbol (w-1)) at proof
  rw [baseCheck,decide_eq_true_eq] at proof
  have ⟨one,two,limit⟩ := proof (by omega)
  have floor := raising (show b.base+1 ≤ w by omega)
  have ceil := raising (show w ≤ b.last+1 by omega)
  rw [one] at floor
  rw [two] at ceil
  simp only [nearSlots,ite_eq_right (show ¬ w ≤ 1 by omega)]
  exact ⟨Nat.le_antisymm ceil floor,limit⟩

end RCompress.Deflate.Learned.Skyline
