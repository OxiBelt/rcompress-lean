import RCompress.Formats.Zstd.Catalogue.Relabel.RedirectSeries
import RCompress.Formats.Zstd.Catalogue.Allocation.FrequencyBill
import RCompress.Formats.Zstd.Catalogue.Allocation.LabelAssignment

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

def frequency (fs : List Frame) (i : Nat) := (requests fs).count i

theorem direct (fs : List Frame) (f : Route) :
    fieldCost f fs = ((requests fs).map (fun i => charge (f i))).sum := by
  induction fs with
  | nil => rfl
  | cons fr fs ih =>
    unfold fieldCost at *
    cases fr <;> simp [requests,fee,ih]

def outside (ids xs : List Nat) (price : Nat → Nat) :=
  ((xs.filter (fun x => !ids.contains x)).map price).sum

theorem account (price : Nat → Nat) {ids : List Nat} (xs : List Nat) (nodup : ids.Nodup) :
    weighted price (fun i => xs.count i) ids + outside ids xs price = (xs.map price).sum := by
  induction xs with
  | nil => rw [histogram price [] nodup (by simp)];rfl
  | cons x xs ih =>
    rw [increment price x xs nodup]
    by_cases mem : x ∈ ids
    · simp [outside,mem] at ih ⊢
      omega
    · simp [outside,mem] at ih ⊢
      omega

def AgreesOff (ids : List Nat) (f g : Route) := ∀ i, i ∉ ids → f i = g i

theorem remainder {ids : List Nat} {f g : Route} (same : AgreesOff ids f g) (xs : List Nat) :
    outside ids xs (fun i => charge (f i)) = outside ids xs (fun i => charge (g i)) := by
  unfold outside
  congr 1
  apply List.map_congr_left
  intro i hit
  have miss := (List.mem_filter.mp hit).2
  rw [same i (by simpa using miss)]

theorem billed (fs : List Frame) {ids : List Nat} (unique : ids.Nodup) (f : Route) :
    fieldCost f fs = invoice charge (ids.map (frequency fs)) (ids.map f) +
      outside ids (requests fs) (fun i => charge (f i)) := by
  rw [direct,← account _ _ unique,← asInvoice]
  rfl

end RCompress.Zstd.Catalogue.Allocation
