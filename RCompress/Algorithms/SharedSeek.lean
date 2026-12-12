import RCompress.Algorithms.SharedRows

namespace RCompress.Shared.Routing
open Brotli

variable {n base i k fuel id : Nat} {ds : List Dictionary} {d : Dictionary} {table : Row}

theorem one (h : View n table i base [d]) (id : Nat) :
    (leaf n table i id).value = lookup n [d] (id-base) := by
  have first := h 0 (by simp)
  simp only [Nat.add_zero,List.take_zero,mass,List.getElem_cons_zero] at first
  simp [leaf,first,singleton]

theorem short (h : View n table i base ds) (size : ds.length ≤ 1) (id fuel : Nat) :
    (seek n table id i ds.length fuel).value = lookup n ds (id-base) := by
  match ds with
  | [] => cases fuel <;> rfl
  | [d] => cases fuel <;> exact one h _
  | _::_::_ => simp at size

theorem at_index (h : View n table i base ds) (small : ds.length ≤ 2^fuel)
    (inside : base ≤ id) :
    (seek n table id i ds.length fuel).value = lookup n ds (id-base) := by
  induction fuel generalizing i base ds with
  | zero => exact short h small _ _
  | succ fuel ih =>
    by_cases tiny : ds.length ≤ 1
    · exact short h tiny _ _
    have high : 1 < ds.length := by omega
    let m := ds.length/2
    have lt : m < ds.length := by unfold m;omega
    have bound := h m lt
    rw [Nat.pow_succ] at small
    rw [seek,ite_eq_right (by omega : ds.length ≠ 0),ite_eq_right (by omega : ds.length ≠ 1)]
    dsimp only
    rw [bound]
    dsimp only
    have eq := lookup_append n (ds.take m) (ds.drop m) (id-base)
    rw [List.take_append_drop] at eq
    rw [eq]
    split
    next low =>
      rw [ite_eq_left (by omega : id-base < mass n (ds.take m))]
      have left := ih (h.take m) (by rw [List.length_take];unfold m;omega) inside
      rw [List.length_take,Nat.min_eq_left (by omega : m ≤ ds.length)] at left
      exact left
    next upper =>
      rw [ite_eq_right (by omega : ¬id-base < mass n (ds.take m)),Nat.sub_sub]
      have right := ih (h.drop m) (by rw [List.length_drop];unfold m;omega) (by omega)
      rw [List.length_drop] at right
      exact right

/-- Reuse the same sorted row for any preference, with one preferred
    cell read and a search in the original coordinates. -/
def remap (n : Nat) (table : Row) (i id : Nat) : Probe :=
  match table[i]? with
  | none => ⟨none,1⟩
  | some c => (seek n table (translate c.base (c.dict.capacity n) id) 0 table.size 6).tick

theorem remap_read (n : Nat) (table : Row) (i id : Nat) : (remap n table i id).reads ≤ 8 := by
  unfold remap
  split
  · decide
  · exact Nat.succ_le_succ (reads ..)

theorem root (n : Nat) (count : ds.length ≤ 64) (id : Nat) :
    (seek n (row n ds) id 0 (row n ds).size 6).value = lookup n ds id := by
  rw [row_size]
  exact at_index (fuel := 6) (view_row n ds) count (Nat.zero_le _)

theorem cell_at (n : Nat) (lt : i < ds.length) :
    (row n ds)[i]? = some ⟨mass n (ds.take i),ds[i]⟩ := by
  simpa using view_row n ds i lt

theorem remap_eq (n : Nat) (count : ds.length ≤ 64) (lt : i < ds.length) (id : Nat) :
    (remap n (row n ds) i id).value = lookup n (ds[i] :: ds.eraseIdx i) id := by
  rw [remap,cell_at _ lt,mapped _ ds i lt]
  exact root _ count _

end RCompress.Shared.Routing
