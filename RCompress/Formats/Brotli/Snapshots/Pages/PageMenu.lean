import RCompress.Formats.Brotli.Snapshots.Pages.ChosenLayout

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow Palette

@[noinline] def selected (vs base : List UInt64) (periods : List Nat) :=
  let offer := choose vs base periods
  realize offer.size (rearrange vs base offer.order) vs

variable {vs base : List UInt64} {periods : List Nat} {row : Packed}

theorem possible (ok : Represents base vs) (cap : base.length ≤ 256)
    (small : vs.length < 65536) (periods : List Nat) :
    ∃ row, selected vs base periods = some row := by
  unfold selected
  exact ready (legal ok _) (by rw [(reorders ..).length_eq];exact cap) small _

theorem correct (ok : Represents base vs) (got : selected vs base periods = some row)
    (i : Nat) : row.load i = vs[i]? :=
  decoded (legal ok _) got i

theorem total (got : selected vs base periods = some row) :
    row.bytes = (choose vs base periods).bytes + Page.charge (base.map UInt64.toNat) := by
  dsimp only [selected] at got
  rw [trueCost got,maskCharge (reorders ..),(optimal vs base periods).2.1]
  rfl

theorem least (got : selected vs base periods = some row) (o : Order) (p : Nat)
    (allowed : p = 0 ∨ p ∈ periods) {other : Packed}
    (competitor : realize p (rearrange vs base o) vs = some other) :
    row.bytes ≤ other.bytes := by
  rw [total got,trueCost competitor,maskCharge (reorders ..)]
  exact Nat.add_le_add_right ((optimal vs base periods).2.2 o p allowed) _

theorem uniform (got : selected vs base periods = some row) :
    row.bytes ≤ Page.charge (ranks base vs) + Page.charge (base.map UInt64.toNat) := by
  rw [total got]
  exact Nat.add_le_add_right ((optimal vs base periods).2.2 .given 0 (.inl rfl)) _

def pageWidths : List Nat := [8,16,32,64,128,256,512,1024]

end RCompress.Brotli.Snapshots.Page
