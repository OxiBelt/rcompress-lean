import RCompress.Algorithms.Periodic

namespace RCompress.LZ

def cycles (xs : Bytes) : Nat → Bytes
  | 0 => []
  | k+1 => cycles xs k ++ xs

theorem cycles_length (xs : Bytes) (k : Nat) :
    (cycles xs k).length = xs.length*k := by
  induction k with
  | zero => simp [cycles]
  | succ k ih => rw [cycles,List.length_append,ih,Nat.mul_succ]

theorem fullCycle (h : Bytes) (d k n : Nat) :
    periodic h d (d*k+n) = periodic h d (d*k) ++ periodic h d n := by
  rw [periodic,List.range_add,List.map_append,List.map_map,periodic,periodic]
  simp only [Function.comp_def,lane,origin,Nat.mul_add_mod_self_left]
  rfl

theorem beginCycle (h xs : Bytes) {n : Nat} (le : n ≤ xs.length) :
    periodic (h++xs) xs.length n = xs.take n := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < n
  · have low : i < xs.length := by omega
    rw [periodic_read inside,lane,origin,List.length_append,Nat.add_sub_cancel,
      Nat.mod_eq_of_lt low,List.getElem?_append_right (by omega),
      show h.length+i-h.length = i by omega,List.getElem?_take]
    simp [inside,List.getElem?_eq_getElem low]
  · rw [List.getElem?_eq_none (by rw [periodic_length];omega),
      List.getElem?_eq_none (by rw [List.length_take];omega)]

theorem cycleForm (h xs : Bytes) (q : Nat) :
    periodic (h++xs) xs.length (xs.length*q) = cycles xs q := by
  induction q with
  | zero => simp [periodic,cycles]
  | succ q ih =>
    rw [Nat.mul_succ,fullCycle,ih,beginCycle h xs (Nat.le_refl _),List.take_length,cycles]

theorem spell (h xs : Bytes) (pos : 0 < xs.length) (n : Nat) :
    periodic (h++xs) xs.length n =
      cycles xs (n/xs.length) ++ xs.take (n%xs.length) := by
  have eq := fullCycle (h++xs) xs.length (n/xs.length) (n%xs.length)
  rw [cycleForm,beginCycle h xs (Nat.le_of_lt (Nat.mod_lt _ pos)),
    Nat.add_comm (xs.length * _),Nat.mod_add_div] at eq
  exact eq

end RCompress.LZ
