import RCompress.Formats.Deflate.BlockChoices
import RCompress.Cost.HeaderRuns

namespace RCompress.Deflate.Split
open LZ

variable {a : Cut.Grid} {u v i : Nat} {x : Cut.Label Piece} {f : Factory}

theorem inclusion (le : u ≤ v) (valid : Cut.Path (graph f a u) i x) :
    Cut.Path (graph f a v) i x := by
  induction valid with
  | origin => exact .origin
  | @edge j e y hit _ ih =>
    obtain ⟨mem,ok⟩ := edge_iff.mp hit
    refine .edge (edge_iff.mpr ⟨?_,ok⟩) ih
    change e.src ∈ Cut.sources v a.stop (j+1)
    rw [Cut.membership]
    have := (Cut.membership u a.stop e.src (j+1)).mp mem
    omega

theorem price_mono (le : u ≤ v) (f : Factory) (a : Cut.Grid) :
    (plan f a v).cost ≤ (plan f a u).cost :=
  (Cut.solved ..).least _ (inclusion le (Cut.solved _ _).path)

theorem more (le : u ≤ v) (m : Builder) (width : Nat) (h xs : Bytes) :
    (compress m width v h xs).length ≤ (compress m width u h xs).length := by
  have best := price_mono le (family m) (Cut.grid width h xs)
  rw [(choice ..).2,(choice ..).2,(encoded ..).2,(encoded ..).2]
  omega

theorem overhead (m : Builder) (width span : Nat) (h xs : Bytes) :
    (compress m width span h xs).length ≤ xs.length+5*max 1 ((xs.length+65534)/65535) := by
  rw [(choice ..).2,store_size];exact Nat.min_le_right ..

def arcs (a : Cut.Grid) (span : Nat) :=
  ((List.range a.stop).map (fun j => ((Cut.schedule span a.stop).prev (j+1)).length)).sum

def visits (a : Cut.Grid) (span : Nat) (measure : Nat → Nat → Nat) :=
  ((List.range a.stop).map (fun j =>
    (((Cut.schedule span a.stop).prev (j+1)).map (fun i => measure i (j+1))).sum)).sum

theorem count_arcs (a : Cut.Grid) (span : Nat) :
    arcs a span ≤ (max 1 span+1)*a.stop := by
  let s := Cut.schedule span a.stop
  have le := Describe.map_total (fun j => (s.prev (j+1)).length) (List.range a.stop)
    s.bound (fun _ _ => s.limit _)
  rw [List.length_range] at le
  exact le

theorem paths_bounded (m : Builder) (a : Cut.Grid) (span : Nat) :
    ((List.range a.stop).map (fun j =>
      ((graph (family m) a span).incoming (j+1)).length)).sum ≤
      ((max 1 span+1)*3)*a.stop := by
  have le := Describe.map_total
    (fun j => ((graph (family m) a span).incoming (j+1)).length) (List.range a.stop)
    ((max 1 span+1)*3) (fun _ _ => count (family m) a (Cut.schedule span a.stop) _)
  rwa [List.length_range] at le

end RCompress.Deflate.Split
