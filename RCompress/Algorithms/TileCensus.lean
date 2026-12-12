import RCompress.Algorithms.TileGaps

namespace RCompress.Brotli.Uniform.Tile

def shifted (q : Nat) := misses.map (fun r => 360360*q+r)

def cycles : Nat → List Nat
  | 0 => []
  | q+1 => cycles q ++ shifted q

theorem shifted_iff {q n : Nat} :
    n ∈ shifted q ↔ n/360360 = q ∧ n%360360 ∈ misses := by
  rw [shifted,List.mem_map]
  constructor
  · rintro ⟨m,h,rfl⟩
    have := misses_range h
    rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt this.2]
    exact ⟨by omega,h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨_,h,Nat.div_add_mod n 360360⟩

theorem shifted_distinct (q : Nat) : (shifted q).Nodup := by
  unfold shifted List.Nodup
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (by intros;omega) misses_nodup

theorem cycles_iff {q n : Nat} :
    n ∈ cycles q ↔ n/360360 < q ∧ n%360360 ∈ misses := by
  induction q with
  | zero => simp [cycles]
  | succ q ih =>
    rw [cycles,List.mem_append,ih,shifted_iff]
    grind

theorem cycles_distinct (q : Nat) : (cycles q).Nodup := by
  induction q with
  | zero => simp [cycles]
  | succ q ih =>
    rw [cycles,List.nodup_append]
    refine ⟨ih,shifted_distinct _,?_⟩
    intro a left b right
    have := (cycles_iff.mp left).1
    have := (shifted_iff.mp right).1
    omega

theorem cycles_size (q : Nat) : (cycles q).length = q*60 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [cycles,List.length_append,ih,shifted,List.length_map,misses_size,Nat.succ_mul]

def exceptions := cycles 46 ++ (shifted 46).filter (· ≤ 16777216)

theorem exceptions_distinct : exceptions.Nodup := by
  rw [exceptions,List.nodup_append]
  refine ⟨cycles_distinct _,List.Pairwise.filter _ (shifted_distinct _),?_⟩
  intro a left b right
  have := (cycles_iff.mp left).1
  have := (shifted_iff.mp (List.mem_filter.mp right).1).1
  omega

theorem exceptions_size : exceptions.length = 2796 := by
  rw [exceptions,List.length_append,cycles_size]
  decide +kernel

theorem exceptions_iff {n : Nat} :
    n ∈ exceptions ↔ 0 < n ∧ n ≤ 16777216 ∧ best n = none := by
  rw [exceptions,List.mem_append,cycles_iff,List.mem_filter,shifted_iff,decide_eq_true_eq,misses_iff]
  by_cases h : n%360360 ∈ misses
  · have := (misses_range h).1
    simp only [h,and_true]
    omega
  · simp [h]

end RCompress.Brotli.Uniform.Tile
