import RCompress.Formats.Zstd.Catalogue.Relabel.BodySegments
import RCompress.Formats.Zstd.Frames
import RCompress.Formats.Zstd.Catalogue.Allocation.PriceExchange

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

def requests : List Frame → List Nat
  | [] => []
  | .skip .. :: fs => requests fs
  | .standard h _ _ :: fs => h.dictionary :: requests fs

def weighted (price weight : Nat → Nat) (ids : List Nat) :=
  (ids.map (fun i => weight i * price i)).sum

theorem asInvoice (price weight : Nat → Nat) (ids : List Nat) (f : Route) :
    weighted (fun i => price (f i)) weight ids = invoice price (ids.map weight) (ids.map f) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    rw [List.map_cons,List.map_cons,invoice,← ih]
    rfl

theorem increment (price : Nat → Nat) (x : Nat) (xs : List Nat) {ids : List Nat}
    (distinct : ids.Nodup) :
    weighted price (fun i => (x::xs).count i) ids =
      (if x ∈ ids then price x else 0) + weighted price (fun i => xs.count i) ids := by
  induction ids with
  | nil => simp [weighted]
  | cons i ids ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    have same := ih tail
    simp only [weighted,List.map_cons,List.sum_cons] at same ⊢
    by_cases eq : x = i
    · subst i
      simp [List.count_cons,fresh,Nat.add_mul] at same ⊢
      omega
    · simp [List.count_cons,eq] at same ⊢
      omega

theorem histogram (price : Nat → Nat) (xs : List Nat) {ids : List Nat}
    (distinct : ids.Nodup) (all : xs ⊆ ids) :
    weighted price (fun i => xs.count i) ids = (xs.map price).sum := by
  induction xs with
  | nil =>
    have zero (ys : List Nat) : (ys.map (fun _ => 0)).sum = 0 := by
      induction ys <;> simp_all
    simp [weighted,zero]
  | cons x xs ih =>
    have mem : x ∈ ids := all (List.mem_cons_self ..)
    rw [increment price x xs distinct,ite_eq_left mem,ih (fun _ hit => all (List.mem_cons_of_mem _ hit)),
      List.map_cons,List.sum_cons]

end RCompress.Zstd.Catalogue.Allocation
