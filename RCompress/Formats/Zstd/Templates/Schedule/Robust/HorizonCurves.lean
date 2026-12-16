import RCompress.Formats.Zstd.Templates.Schedule.Robust.CappedMetrics

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def Dominates (x y : Point) :=
  x.bytes ≤ y.bytes ∧ x.retained ≤ y.retained ∧ x.writes ≤ y.writes ∧ x.probes ≤ y.probes ∧
    (x.bytes < y.bytes ∨ x.retained < y.retained ∨ x.writes < y.writes ∨ x.probes < y.probes)

instance (x y : Point) : Decidable (Dominates x y) := by unfold Dominates;infer_instance

def frontier (xs : List Point) := xs.filter fun x => !(xs.any fun y => decide (Dominates y x))

theorem onFrontier (xs : List Point) (x : Point) :
    x ∈ frontier xs ↔ x ∈ xs ∧ ∀ y ∈ xs, ¬Dominates y x := by simp [frontier]

/-- A policy with more logical work at the same block and batch
    widths needs a strict wire improvement to survive. -/
theorem needsSaving {xs : List Point} {v : Bytes} {w h b : Nat}
    (base : metric w h none v ∈ xs)
    (competes : metric w h (some b) v ∈ frontier xs)
    (checked : 0 < (extraWork b none (batches h w v)).checked) :
    (encode b h w v).length < (buffered h w v).length := by
  have no := ((onFrontier xs _).mp competes).2 _ base
  have a := bytes w h none v
  have c := bytes w h (some b) v
  simp only [metric,code,Dominates] at no a c
  omega

end Robust

end RCompress.Zstd.Templates.Schedule
