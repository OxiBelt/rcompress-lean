import RCompress.Formats.Brotli.Snapshots.PackedLabels

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

structure Flat where
  dir : Directory
  words : Array UInt64

def flat (s : Online.Buffer) : Flat := ⟨directory s,s.table⟩

def Flat.load (p : Flat) (i : Nat) : Option UInt64 :=
  (p.dir.index i).bind fun k => p.words[k]?

def Flat.bytes (p : Flat) := p.dir.indices.bytes.size+8*p.words.size

variable {vs : List UInt64} {s : Online.Buffer} {k : Nat}

theorem flatEq (h : Online.build k vs = some s) (i : Nat) :
    (flat s).load i = vs[i]? := by
  rw [Flat.load,flat,directoryRead]
  exact (Online.output h).2 i

theorem dataSize (h : Online.build k vs = some s) :
    (flat s).bytes = (bits (support vs).length * vs.length+7)/8+8*(support vs).length := by
  have eq := sizeEq (Online.invariant h).1
  rw [Array.length_toList] at eq
  simp only [Flat.bytes,flat,(layout h).2.2,eq]

theorem narrow (h : Online.build k vs = some s) (le : k ≤ 16) :
    (flat s).dir.indices.stride ≤ 4 := by
  have cap := (Online.invariant h).2.1
  have eq := sizeEq (Online.invariant h).1
  rw [Array.length_toList] at eq
  rw [flat,(layout h).2.1,Snapshots.width]
  omega

theorem traffic {w : Nat} (h : w ≤ 4) (i : Nat) :
    Wire.IndexBits.needed (w*i) w =
      if w = 0 then 0 else if w = 3 ∧ (i%8 = 2 ∨ i%8 = 5) then 2 else 1 := by
  have finite : ∀ a : Fin 5, ∀ b : Fin 8,
      Wire.IndexBits.needed (a.val*b.val) a.val =
        if a.val = 0 then 0 else if a.val = 3 ∧ (b.val = 2 ∨ b.val = 5) then 2 else 1 :=
    by decide +kernel
  have value := finite ⟨w,by omega⟩ ⟨i%8,by omega⟩
  have same : (w*i)%8 = (w*(i%8))%8 := by
    rw [Nat.mul_mod w i,Nat.mul_mod w (i%8),Nat.mod_mod]
  unfold Wire.IndexBits.needed at *
  rw [same]
  exact value

end Palette

end RCompress.Brotli.Snapshots
