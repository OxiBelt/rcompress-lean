import RCompress.Formats.Brotli.Snapshots.Pages.PreferredStorage
import RCompress.Formats.Brotli.Snapshots.PooledCharge

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow Palette

theorem successCost {s : Online.Buffer} {k : Nat} {vs : List UInt64} (ps : List Nat)
    (built : Online.build k vs = some s) (limit : k ≤ 256) (small : vs.length < 65536) :
    (create k ps vs).bytes = min ((choose vs s.table.toList ps).bytes +
      Page.charge (s.table.toList.map UInt64.toNat)) (8*vs.length) := by
  obtain ⟨ok,cap,_⟩ := Online.invariant built
  have bound : s.table.toList.length ≤ 256 := by simpa using Nat.le_trans cap limit
  obtain ⟨a,got⟩ := possible ok bound small ps
  simp only [create,built,got,protectedSize,total got]

theorem noMore {k : Nat} {vs : List UInt64} (ps : List Nat)
    (limit : k ≤ 256) (small : vs.length < 65536) :
    (create k ps vs).bytes ≤ (localize true k vs).bytes := by
  cases h : Online.build k vs with
  | none => simp [create,h,localize,raw,Storage.bytes]
  | some s =>
    have eq := (Online.invariant h).2.2.1
    have ids : (directory s).indices.bytes.size =
        Page.charge (ranks s.table.toList vs) := by
      simp only [directory,Narrow.length,eq,Page.charge]
    have representatives :
        (tighten s).entries.bytes.size = Page.charge (s.table.toList.map UInt64.toNat) := by
      simp only [tighten,Narrow.length,Page.charge]
    have low := (optimal vs s.table.toList ps).2.2 .given 0 (.inl rfl)
    rw [successCost ps h limit small]
    simp only [localize,h,↓reduceIte,Storage.bytes,Tight.bytes]
    change _ ≤ (directory s).indices.bytes.size + (tighten s).entries.bytes.size
    rw [ids,representatives]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.add_le_add_right low _)

theorem compare {ws : List Bytes} {k : Nat} (ps : List Nat)
    (m : Segment.Tile.Layout) (limit : k ≤ 256) (small : ws.length < 65536) (n : Nat) :
    (Page.builder m k ps n ws).payload ≤
      (Palette.guarded m k (fun _ => .compact) n ws).payload := by
  rw [Palette.charge]
  rw [Nat.le_min]
  constructor
  · exact noMore (vs := labels m ws) ps limit (by simpa [labels] using small)
  · have h := Page.limited k ps (labels m ws)
    rw [labels,List.length_map] at h
    exact h

theorem guard (m : Segment.Tile.Layout) (k : Nat) (ps : List Nat) :
    Palette.Pool.Within (Page.builder m k ps) := by
  intro n ws
  have h := Page.limited k ps (labels m ws)
  rw [labels,List.length_map] at h
  exact h

end RCompress.Brotli.Snapshots.Page
