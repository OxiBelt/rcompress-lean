import RCompress.Formats.Brotli.Snapshots.Pages.ThinHeader

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

namespace Ends

def widths (p : Nat) (xs : List Nat) := (splitRows p xs).map Narrow.width

theorem priorFull {p i : Nat} (pos : 0 < p) {xs : List Nat}
    (later : i+1 < amount p xs.length) :
    (chunk xs.toArray p i).length = p := by
  have early : ¬xs.length ≤ p*(i+1) :=
    fun le => Nat.not_le.mpr later ((minimal pos).mpr le)
  rw [Nat.mul_succ] at early
  rw [Page.length,Nat.min_eq_left (by omega : p ≤ xs.length-p*i)]

theorem factor {u : Nat} {xs : List Nat} (exact : xs.length = 8*u) :
    Page.charge xs = u*Narrow.width xs := by
  rw [Page.charge,exact,←Nat.mul_assoc,Nat.mul_comm _ 8,Nat.mul_assoc,
    Nat.mul_comm (Narrow.width xs) u]
  omega

theorem address {u : Nat} (pos : 0 < u) {xs : List Nat} {j : Nat}
    (live : j < amount (8*u) xs.length) :
    (Narrow.join ((slabs (8*u) xs).take j)).length =
      u*((widths (8*u) xs).take j).sum := by
  rw [slabs,widths,←List.map_take,←List.map_take,payload]
  induction j with
  | zero => simp
  | succ j ih =>
    have taken := ih (by omega)
    have len : j < (splitRows (8*u) xs).length := by rw [count];omega
    have hit := atPage (xs := xs) (p := 8*u) (j := j) (by omega)
    rw [List.getElem?_eq_getElem len] at hit
    have eq := Option.some.inj hit
    have full := priorFull (by omega : 0 < 8*u) live
    rw [List.take_succ_eq_append_getElem len,eq,List.map_append,List.map_append,
      List.sum_append,List.sum_append,List.map_singleton,List.map_singleton,List.sum_singleton,
      List.sum_singleton,taken,factor full,Nat.mul_add]

theorem extent (p : Nat) (xs : List Nat) :
    (widths p xs).length = amount p xs.length := by rw [widths,List.length_map,count]

end Ends

end RCompress.Brotli.Snapshots.Page
