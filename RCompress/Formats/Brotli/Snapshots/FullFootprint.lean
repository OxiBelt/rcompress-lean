import RCompress.Formats.Brotli.Snapshots.PaletteRead
import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

theorem capacity16 {vs : List UInt64} {s : Online.Buffer} {k : Nat}
    (h : Online.build k vs = some s) (cap : k ≤ 16) :
    (flat s).bytes ≤ (vs.length+1)/2+128 ∧ (tighten s).bytes ≤ (vs.length+1)/2+128 := by
  have live := (Online.invariant h).2.1
  have eq := sizeEq (Online.invariant h).1
  rw [Array.length_toList] at eq
  have width : bits (support vs).length ≤ 4 := by rw [Snapshots.width];omega
  have mul := Nat.mul_le_mul_right vs.length width
  have bound := noLarger h
  rw [dataSize h] at bound ⊢
  omega

theorem noGrowth (mode : Bool) {k : Nat} (cap : k ≤ 16)
    {vs : List UInt64} (many : 18 ≤ vs.length) :
    (localize mode k vs).bytes ≤ 8*vs.length := by
  rw [localize]
  cases h : Online.build k vs with
  | none => simp [Storage.bytes]
  | some b =>
    have a := capacity16 h cap
    cases mode <;> simp only [Bool.false_eq_true,↓reduceIte,Storage.bytes] <;> omega

/-- Keep raw masks if the candidate would increase payload storage.
    The guard uses the materialized payload size. -/
def protect (m : Tile.Layout) (cap : Nat) (method : Form) (ws : List Bytes) :=
  let plan := prepare m cap method ws
  if plan.bytes ≤ 8*ws.length then plan else prepare m cap .raw ws

def guarded (m : Tile.Layout) (cap : Nat) (choose : Nat → Form) : Builder :=
  fun n ws => freeze (protect m cap (choose n) ws)

theorem safe (m : Tile.Layout) (cap : Nat) (choose : Nat → Form) :
    Verified (guarded m cap choose) := by
  intro n ws
  dsimp only [guarded,protect]
  split
  · exact builds m cap choose n ws
  · exact builds m cap (fun _ => .raw) n ws

theorem charge (m : Tile.Layout) (cap : Nat) (choose : Nat → Form)
    (n : Nat) (ws : List Bytes) :
    (guarded m cap choose n ws).payload =
      min (prepare m cap (choose n) ws).bytes (8*ws.length) := by
  dsimp only [guarded,protect,freeze]
  split
  next h => exact (Nat.min_eq_left h).symm
  next h =>
    rw [Nat.min_eq_right (by omega)]
    simp [prepare,Storage.bytes,labels]

theorem threshold17 {vs : List UInt64} {s : Online.Buffer}
    (h : Online.build 16 vs = some s) (n : vs.length = 17)
    (full : (support vs).length = 16) :
    (flat s).bytes = 8*vs.length+1 := by
  rw [dataSize h,n,full]
  decide +kernel

end Palette

end RCompress.Brotli.Snapshots
