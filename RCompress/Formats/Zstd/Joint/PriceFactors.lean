import RCompress.Formats.Zstd.Joint.PriceContext
import RCompress.Formats.Zstd.Joint.PendingMerge

namespace RCompress.Zstd.Joined.Stored.Compact.Box
open RCompress.Zstd.Quotient

def adjustment (k : Kind) (a b : Option Nat) (n : Nat) : Int :=
  (delta k a n : Int) - delta k b n

def tariffPeak (k : Kind) (a b : Option Nat) (h : Nat) :=
  let x := k.witness a
  let y := k.witness b
  let m := k.meter.margin x y h
  Peak.mk m.pos (m.value - k.meter.change x y 0)

theorem shifted (k : Kind) (a b : Option Nat) (n : Nat) :
    adjustment k a b n = k.meter.change (k.witness a) (k.witness b) n -
      k.meter.change (k.witness a) (k.witness b) 0 := by
  have := k.meter.ordered (Nat.le_add_right (k.witness a) n)
  have := k.meter.ordered (Nat.le_add_right (k.witness b) n)
  simp only [adjustment,delta,Meter.change,Nat.add_zero]
  omega

theorem tariffBest (k : Kind) (a b : Option Nat) (h : Nat) :
    Peak.Maximum (adjustment k a b) h (tariffPeak k a b h) := by
  obtain ⟨low,eq,high⟩ := k.meter.highest (k.witness a) (k.witness b) h
  refine ⟨low,?_,?_⟩
  · rw [shifted];simp only [tariffPeak,eq]
  · intro p fit
    rw [shifted]
    exact Int.sub_le_sub_right (high _ fit) _

def excess (x y : Late) (p : Nat) : Int :=
  let a := x.resolve p
  let b := y.resolve p
  (a.2 : Int) + gap a.1 b.1 - b.2

def pricePeak (x y : Late) (i : Nat) :=
  Peak.best (excess x y) (Pending.Merge.scan i x y)

theorem priceBest (x y : Late) (i : Nat) :
    Peak.Maximum (excess x y) i (pricePeak x y i) := by
  have points : Pending.Merge.scan i x y ≠ [] := by
    intro no
    obtain ⟨q,hit,_⟩ := Pending.Bands.cover x y (Nat.zero_le i)
    have := Pending.Merge.mem.mpr hit
    rw [no] at this;contradiction
  obtain ⟨hit,eq,high⟩ := Peak.chosen (excess x y) points
  refine ⟨Pending.Bands.within (Pending.Merge.mem.mp hit),eq,?_⟩
  intro p earlier
  obtain ⟨q,mem,_,same,other⟩ := Pending.Bands.cover x y earlier
  have keep : excess x y p = excess x y q := by simp only [excess,same,other]
  rw [keep]
  exact high q (Pending.Merge.mem.mpr mem)

theorem probes (u : Bool) (x y : Position) (i : Nat) :
    ((litKind u).meter.trials ((litKind u).witness x.key.lit) i).length +
      (Kind.sequences.meter.trials (Kind.sequences.witness x.key.seq) (i/3)).length +
      (Pending.Merge.scan i x.late y.late).length ≤ 81 := by
  have lit : ((litKind u).meter.trials ((litKind u).witness x.key.lit) i).length ≤ 4 := by
    cases u <;> exact Meter.count ..
  have seq : (Kind.sequences.meter.trials (Kind.sequences.witness x.key.seq) (i/3)).length ≤ 4 :=
    Meter.count ..
  have := Pending.Merge.cap i x.late y.late
  omega

end RCompress.Zstd.Joined.Stored.Compact.Box
