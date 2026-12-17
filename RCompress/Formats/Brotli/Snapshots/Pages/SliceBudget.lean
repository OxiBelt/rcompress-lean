import RCompress.Formats.Brotli.Snapshots.Pages.RowSlices

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

theorem initial (xs : List Nat) (p k : Nat) :
    ((List.range k).map (chunk xs.toArray p)).flatten = xs.take (p*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.flatten_append,ih,Nat.mul_succ,List.take_add]
    simp [view]

theorem enough {p : Nat} (pos : 0 < p) (n : Nat) : n ≤ p*amount p n := by
  by_cases z : n = 0
  · omega
  · rw [amount,ite_eq_right z,Nat.mul_comm]
    have lt : n-1 < ((n-1)/p+1)*p := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self ((n-1)/p))
    omega

theorem minimal {p n k : Nat} (pos : 0 < p) : amount p n ≤ k ↔ n ≤ p*k := by
  by_cases z : n = 0
  · simp [z,amount]
  · rw [amount,ite_eq_right z,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul pos,Nat.mul_comm p]
    omega

theorem reassembly {p : Nat} (pos : 0 < p) (xs : List Nat) :
    (splitRows p xs).flatten = xs := by
  rw [splitRows,initial,List.take_of_length_le (enough pos _)]

theorem volume {p : Nat} (pos : 0 < p) (xs : List Nat) :
    ((splitRows p xs).map List.length).sum = xs.length := by
  rw [←List.length_flatten,reassembly pos]

theorem inherited {p : Nat} (pos : 0 < p) {xs ys : List Nat} (h : ys ∈ splitRows p xs) :
    ys ⊆ xs := by
  intro x hx
  have mem : x ∈ (splitRows p xs).flatten := List.mem_flatten.mpr ⟨ys,h,hx⟩
  rwa [reassembly pos] at mem

theorem pageSize {p : Nat} (pos : 0 < p) {xs ys : List Nat} (h : ys ∈ splitRows p xs) :
    0 < ys.length ∧ ys.length ≤ p := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  rw [length]
  have hit := List.mem_range.mp hi
  have strict : i < amount p xs.length := hit
  have prev : ¬xs.length ≤ p*i := fun le =>
    Nat.not_lt_of_ge ((minimal pos).mpr le) strict
  omega

end RCompress.Brotli.Snapshots.Page
