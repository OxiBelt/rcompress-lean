import RCompress.Formats.Zstd.Catalogue.Relabel.ShortestField

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

/-- If slot a was already assigned in the tail, give its source the
    old head slot b. Otherwise all tail assignments stay unchanged. -/
def displace (a b x : Nat) := if x = a then b else x

variable {a b : Nat} {ys slots : List Nat}

theorem noCollision (unique : (b::ys).Nodup) (a : Nat) :
    (ys.map (displace a b)).Nodup := by
  obtain ⟨absent,distinct⟩ := List.nodup_cons.mp unique
  rw [List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ distinct
  intro x y hx hy ne
  unfold displace
  split <;> split <;> grind

theorem inside (unique : (b::ys).Nodup) (sub : b::ys ⊆ a::slots) :
    ys.map (displace a b) ⊆ slots := by
  intro y hit
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
  have old := List.mem_cons.mp (sub (List.mem_cons_self ..))
  have other := List.mem_cons.mp (sub (List.mem_cons_of_mem _ mem))
  have different := (List.nodup_cons.mp unique).1
  rw [displace];split <;> grind

theorem unmoved (missing : a ∉ ys) (b : Nat) :
    ys.map (displace a b) = ys := by
  apply List.map_congr_left (g := id) (l := ys) (f := displace a b) _ |>.trans (List.map_id _)
  intro x mem
  have ne : x ≠ a := by intro same;exact missing (same ▸ mem)
  simp [displace,ne]

end RCompress.Zstd.Catalogue.Allocation
