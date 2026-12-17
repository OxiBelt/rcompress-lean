import RCompress.Formats.Brotli.Snapshots.Pages.SliceBudget

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

def slabs (p : Nat) (xs : List Nat) := (splitRows p xs).map compress

def charge (xs : List Nat) := (Narrow.width xs*xs.length+7)/8

theorem room {j : Nat} {xs : List Nat} (lt : j < xs.length) :
    (compress xs).stride*j + (compress xs).stride ≤ 8*(compress xs).bytes.size := by
  have le := Nat.mul_le_mul_left (Narrow.width xs) (show j+1 ≤ xs.length from lt)
  rw [Nat.mul_succ] at le
  rw [Narrow.length]
  change Narrow.width xs*j+Narrow.width xs ≤ _
  omega

theorem payload (ps : List (List Nat)) :
    (join (ps.map compress)).length = (ps.map charge).sum := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    change ((compress x).bytes.toList ++ join (xs.map compress)).length = _
    rw [List.length_append,Array.length_toList,Narrow.length,ih,List.map_cons,List.sum_cons,charge]

theorem atMost {xs : List Nat} (small : ∀ x ∈ xs, x < 256) : Narrow.width xs ≤ 8 :=
  Narrow.minimum.mpr small

theorem linear {ps : List (List Nat)} (small : ∀ xs ∈ ps, ∀ x ∈ xs, x < 256) :
    (ps.map charge).sum ≤ (ps.map List.length).sum := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons xs ps ih =>
    have low := ih (fun ys h => small _ (List.mem_cons_of_mem _ h))
    have cap := Nat.mul_le_mul_right xs.length (atMost (small xs List.mem_cons_self))
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,charge]
    omega

theorem space {p : Nat} (pos : 0 < p) {xs : List Nat} (small : ∀ x ∈ xs, x < 256) :
    (join (slabs p xs)).length ≤ xs.length := by
  have low := linear (ps := splitRows p xs)
    (fun ys h x mem => small x (inherited pos h mem))
  rwa [slabs,payload,←volume pos xs]

theorem admitted {p : Nat} (pos : 0 < p) {xs : List Nat}
    (small : ∀ x ∈ xs, x < 256) (bound : xs.length < 65536) :
    ∃ flat, Narrow.flatten (slabs p xs) = some flat := by
  have data := Nat.lt_of_le_of_lt (space pos small) bound
  have entries : (slabs p xs).all (fun s => s.stride < 256) = true := by
    apply List.all_eq_true.mpr
    intro s h
    obtain ⟨ys,hit,rfl⟩ := List.mem_map.mp h
    have width := atMost (xs := ys) (fun x mem => small x (inherited pos hit mem))
    exact decide_eq_true (Nat.lt_of_le_of_lt width (by decide : 8 < 256))
  simp [Narrow.flatten,data,entries]

end RCompress.Brotli.Snapshots.Page
