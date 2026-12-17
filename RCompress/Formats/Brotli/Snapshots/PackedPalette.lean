import RCompress.Formats.Brotli.Snapshots.PaletteRead

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

structure Tight where
  dir : Directory
  entries : Wire.Narrow.Segment

def tighten (s : Online.Buffer) : Tight :=
  ⟨directory s,Wire.Narrow.compress (s.table.toList.map UInt64.toNat)⟩

def Tight.load (p : Tight) (i : Nat) : Option UInt64 :=
  (p.dir.index i).map fun k => UInt64.ofNat (p.entries.get k)

def Tight.bytes (p : Tight) := p.dir.indices.bytes.size+p.entries.bytes.size

variable {vs : List UInt64} {s : Online.Buffer} {k : Nat}

theorem value {a : Array UInt64} {i : Nat} (h : i < a.size) :
    UInt64.ofNat ((Wire.Narrow.compress (a.toList.map UInt64.toNat)).get i) = a[i] := by
  have fit : i < (a.toList.map UInt64.toNat).length := by simpa
  rw [Wire.Narrow.at_index fit,List.getElem_map]
  simp

theorem tightEq (h : Online.build k vs = some s) (i : Nat) :
    (tighten s).load i = vs[i]? := by
  have actual := (Online.output h).2 i
  simp only [Tight.load,tighten,directoryRead]
  rw [←actual]
  cases hit : s.stream[i]? with
  | none => rfl
  | some j =>
    have mem : j ∈ s.stream.toList := by simpa using Array.mem_of_getElem? hit
    have ok := Online.invariant h
    rw [ok.2.2.1] at mem
    have bound := live ok.1 mem
    rw [Array.length_toList] at bound
    rw [Option.map_some,Option.bind_some,Array.getElem?_eq_getElem bound,value bound]

theorem storage (h : Online.build k vs = some s) :
    (tighten s).bytes = (bits (support vs).length*vs.length+7)/8 +
      ((tighten s).entries.stride*(support vs).length+7)/8 := by
  have eq := sizeEq (Online.invariant h).1
  simp only [Tight.bytes,tighten,(layout h).2.2,Wire.Narrow.length,List.length_map,eq]
  rfl

theorem threshold (h : Online.build k vs = some s) (w : Nat) :
    (tighten s).entries.stride ≤ w ↔ ∀ x ∈ vs, x.toNat < 2^w := by
  have ok := (Online.invariant h).1
  change Wire.Narrow.width _ ≤ w ↔ _
  rw [Wire.Narrow.minimum]
  simp only [List.forall_mem_map,ok.2]

theorem noLarger (h : Online.build k vs = some s) : (tighten s).bytes ≤ (flat s).bytes := by
  have bound := (threshold h 64).mpr fun x _ => UInt64.toNat_lt x
  have cost := Nat.mul_le_mul_right (support vs).length bound
  rw [storage h,dataSize h]
  omega

end Palette

end RCompress.Brotli.Snapshots
