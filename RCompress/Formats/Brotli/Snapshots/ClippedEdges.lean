import RCompress.Formats.Brotli.Snapshots.FirstFlags
import RCompress.Formats.Brotli.Segmentation.ObservationSets

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

def jump (q t : State) : State := (step q.1 t.1,step q.2 t.2)
def child (n : Nat) (q t : State) := clip n (jump q t)

def edges (n : Nat) (q : State) :=
  (Joint.alphabet.map (child n q)).eraseDups

theorem legal {q t : State} (ok : Valid q) (hit : t ∈ Joint.alphabet) (n : Nat) :
    Valid (child n q t) := by
  have h := Joint.widths hit
  simp only [Valid,child,clip,jump,step] at ok ⊢
  split <;> split <;> omega

theorem member {r q : State} {n : Nat} :
    r ∈ edges n q ↔ ∃ x : UInt8, r = child n q (Joint.tag x) := by
  rw [edges,List.mem_eraseDups,List.mem_map]
  constructor
  · rintro ⟨t,h,rfl⟩
    exact ⟨Joint.sample t,by rw [Joint.selected h]⟩
  · rintro ⟨x,rfl⟩;exact ⟨_,Joint.actual x,rfl⟩

theorem unique (n : Nat) (q : State) : (edges n q).Nodup := Tile.unique _

theorem branch (n : Nat) (q : State) :
    0 < (edges n q).length ∧ (edges n q).length ≤ 5 := by
  have h : child n q (Joint.tag 0) ∈ edges n q := member.mpr ⟨0,rfl⟩
  refine ⟨List.length_pos_of_mem h,?_⟩
  have sub : edges n q ⊆ Joint.alphabet.map (child n q) := fun _ h => List.mem_eraseDups.mp h
  exact (unique n q).length_le_of_subset sub

theorem reachable {r q : State} {n : Nat} (ok : Valid q) (h : r ∈ edges n q) : Valid r := by
  obtain ⟨x,rfl⟩ := member.mp h
  exact legal ok (Joint.actual x) n

theorem fixed {r q : State} {n : Nat} (h : r ∈ edges n q) : clip n r = r := by
  obtain ⟨x,rfl⟩ := member.mp h
  simp [child,clip]

theorem complete (q : State) (n : Nat) (x : UInt8) :
    child n q (Joint.tag x) ∈ edges n q := member.mpr ⟨x,rfl⟩

end RCompress.Brotli.Snapshots
