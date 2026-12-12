import RCompress.Algorithms.SharedSeek

namespace RCompress.Shared.Routing
open Brotli

/-- Test the preferred dictionary immediately. For the preceding
    interval subtract the preferred capacity. The following interval
    retains its original coordinates. Both searches exclude the cell
    already examined. -/
def focus (n : Nat) (table : Row) (i id : Nat) : Probe :=
  match table[i]? with
  | none => ⟨none,1⟩
  | some c =>
    let size := c.dict.capacity n
    if id < size then ⟨c.dict.get n id,1⟩
    else if id-size < c.base then (seek n table (id-size) 0 i 6).tick
    else (seek n table id (i+1) (table.size-(i+1)) 6).tick

theorem focus_read (n : Nat) (table : Row) (i id : Nat) : (focus n table i id).reads ≤ 8 := by
  unfold focus
  split
  · decide
  dsimp only
  split
  · exact Nat.succ_le_succ (Nat.zero_le _)
  split <;> exact Nat.succ_le_succ (reads ..)

variable {n i id : Nat} {ds : List Dictionary}

theorem focus_hit (lt : i < ds.length) (early : id < ds[i].capacity n) :
    (focus n (row n ds) i id).reads = 1 := by
  simp only [focus,cell_at _ lt,early,↓reduceIte]

theorem mass_step (n : Nat) (lt : i < ds.length) :
    mass n (ds.take (i+1)) = mass n (ds.take i) + ds[i].capacity n := by
  rw [List.take_add_one,List.getElem?_eq_getElem lt,mass_append]
  simp [mass]

theorem focus_eq (n : Nat) (count : ds.length ≤ 64) (lt : i < ds.length) (id : Nat) :
    (focus n (row n ds) i id).value = lookup n (ds[i] :: ds.eraseIdx i) id := by
  simp only [focus,cell_at _ lt,row_size,List.eraseIdx_eq_take_drop_succ,lookup]
  by_cases early : id < ds[i].capacity n
  · rw [ite_eq_left early,ite_eq_left early]
  rw [ite_eq_right early,ite_eq_right early,lookup_append]
  by_cases front : id-ds[i].capacity n < mass n (ds.take i)
  · rw [ite_eq_left front,ite_eq_left front]
    have left := at_index (fuel := 6) ((view_row n ds).take i)
      (by rw [List.length_take];omega) (Nat.zero_le (id-ds[i].capacity n))
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)] at left
    exact left
  · rw [ite_eq_right front,ite_eq_right front]
    have right := at_index (fuel := 6) ((view_row n ds).drop (i+1))
      (by rw [List.length_drop];omega) (id := id) (by rw [mass_step n lt];omega)
    rw [Nat.zero_add,Nat.zero_add,List.length_drop,mass_step n lt] at right
    rw [Nat.sub_sub,Nat.add_comm (ds[i].capacity n)]
    exact right

def probe (n : Nat) (r : Row) (which : Option Nat) (id : Nat) := match which with
  | none => seek n r id 0 r.size 6
  | some i => focus n r i id

theorem probe_reads (n : Nat) (r : Row) (which : Option Nat) (id : Nat) :
    (probe n r which id).reads ≤ 8 := by
  cases which with
  | none => exact Nat.le_trans (reads ..) (by decide : 6+1 ≤ 8)
  | some i => exact focus_read ..

theorem probe_eq (n : Nat) (count : ds.length ≤ 64) (which : Option Nat) (id : Nat) :
    (probe n (row n ds) which id).value =
      match which with
      | none => lookup n ds id
      | some i => ds[i]?.bind fun d => lookup n (d :: ds.eraseIdx i) id := by
  cases which with
  | none => exact root n count _
  | some i =>
    by_cases here : i < ds.length
    · simpa only [probe,List.getElem?_eq_getElem here,Option.bind_some] using focus_eq n count here id
    · have miss : (row n ds)[i]? = none := Array.getElem?_eq_none (by rw [row_size];omega)
      simp [probe,focus,miss,List.getElem?_eq_none (Nat.le_of_not_gt here)]

end RCompress.Shared.Routing
