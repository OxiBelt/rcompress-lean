import RCompress.Formats.Brotli.Snapshots.Pages.EndpointSelection
import RCompress.Formats.Brotli.Snapshots.Pages.CombinedTraffic
import RCompress.Formats.Brotli.Snapshots.LayoutPrices

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

namespace Ends

open Palette

def windowFee (offset w : Nat) : Access :=
  if w = 0 then ⟨0,0,0⟩ else ⟨1,IndexBits.needed (w*offset) w,1⟩

def directoryFee (w j : Nat) : Access :=
  if w = 0 then ⟨0,0,0⟩ else ⟨1,mergedBytes w j,if j = 0 then 1 else 2⟩

def labelsFee (i : Nat) : Stream → Access
  | .single _ seg => windowFee i seg.stride
  | .sliced fields =>
    let block := 8*fields.units
    let j := i/block
    let width := (fields.combined j).2
    plus (directoryFee fields.index.stride j) (windowFee (i%block) width)

/-- Charge only in-range requests to resident tables. -/
def query (row : Compressed) (i : Nat) : Access :=
  let k := (row.stream.get i).getD 0
  plus (labelsFee i row.stream) (windowFee k row.values.stride)

def metric (row : Compressed) (indices : List Nat) : Bill :=
  ⟨row.bytes,indices.foldl (fun a i => plus a (query row i)) ⟨0,0,0⟩⟩

theorem probes (row : Compressed) (i : Nat) :
    (query row i).probes ≤ 3 ∧ (query row i).extracts ≤ 4 := by
  unfold query
  cases row.stream <;> simp only [labelsFee,directoryFee,windowFee,plus]
  all_goals repeat' split
  all_goals simp

def candidates (vs base : List UInt64) (us : List Nat) (indices : List Nat) :=
  menu.flatMap fun o =>
    let book := rearrange vs base o
    (0::us).map fun u => ((o,u),metric (table u book vs) indices)

def front {α : Type} (pairs : List (α × Bill)) :=
  pairs.filter fun x => !(pairs.any fun y => dominate y.2 x.2)

theorem present {α : Type} {pairs : List (α × Bill)} {x : α × Bill} :
    x ∈ front pairs ↔ x ∈ pairs ∧ ∀ y ∈ pairs,
      y.2.retained ≤ x.2.retained → y.2.queries.probes ≤ x.2.queries.probes →
      y.2.queries.bytes ≤ x.2.queries.bytes → y.2.queries.extracts ≤ x.2.queries.extracts →
      y.2 = x.2 := by
  have law (y : α × Bill) :
      dominate y.2 x.2 = false ↔
      (y.2.retained ≤ x.2.retained → y.2.queries.probes ≤ x.2.queries.probes →
       y.2.queries.bytes ≤ x.2.queries.bytes → y.2.queries.extracts ≤ x.2.queries.extracts →
       y.2 = x.2) := by
    simp only [←Bool.not_eq_true,dominate,Bool.and_eq_true,decide_eq_true_eq]
    grind
  simp [front,law]

end Ends

end RCompress.Brotli.Snapshots.Page
