import RCompress.Formats.Brotli.Snapshots.PooledRows
import RCompress.Formats.Brotli.Snapshots.FullFootprint
import RCompress.Formats.Shared.Masks.ReuseIdentity

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

namespace Pool
open Shared Shared.Masks

def used (rs : Bank) := (rs.toList.map RowBank.payload).sum
def cost (p : Collection) := (p.toList.map used).sum

def Within (f : Builder) := ∀ n ws, (f n ws).payload ≤ 8*ws.length

theorem bounded (m : Tile.Layout) (k : Nat) (select : Nat → Form) :
    Within (guarded m k select) := by
  intro n ws
  rw [Palette.charge]
  exact Nat.min_le_right _ _

theorem scale {a b : Nat → Nat} (ns : List Nat) (le : ∀ i ∈ ns, a i ≤ 8*b i) :
    (ns.map a).sum ≤ 8*(ns.map b).sum := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have now := le n List.mem_cons_self
    have later := ih (fun i hi => le i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons,List.sum_cons]
    omega

theorem perName {f : Builder} (limit : Within f) (w : WordList) (k : Nat) :
    used (indexed f w k) ≤ 8*Tile.Page.usage w k 28 := by
  simp only [used,indexed,List.toList_toArray,List.map_map,Tile.Page.usage]
  apply scale
  intro i _
  have bound := limit (i+4) (batch w k (i+4))
  simpa [batch] using bound

theorem aggregate {f : Builder} (limit : Within f) (l : Library) (xs : List Need) :
    cost (allocate f l xs) ≤ 8*footprint l xs := by
  simp only [cost,view,footprint,Shared.Masks.extent,List.map_map]
  exact scale _ (fun _ _ => perName limit _ _)

theorem fileBudget {t : Tables} (valid : t.Valid) (s : Standard)
    {f : Builder} (limit : Within f) (policy : Policy) {k : Nat}
    (fits : ∀ i b, policy i b ≤ k) :
    let l := library s t
    cost (allocate f l (requests l policy t.map.pairs)) ≤ 14336*k := by
  have h := fileBound valid s .compact policy fits
  dsimp only at h
  rw [physical] at h
  exact Nat.le_trans (aggregate limit _ _) (by omega)

end Pool

end Palette

end RCompress.Brotli.Snapshots
