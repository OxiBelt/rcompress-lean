import RCompress.Formats.Brotli.Snapshots.Pages.GroupedRow
import RCompress.Formats.Brotli.Snapshots.LabelMinimum

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow Palette

theorem permuted {a b vs : List UInt64} (ok : Represents a vs) (eq : b.Perm a) :
    Represents b vs := ⟨eq.nodup_iff.mpr ok.1,fun _ => eq.mem_iff.trans (ok.2 _)⟩

inductive Order where
  | given
  | reversed
  | frequent
  deriving BEq, DecidableEq, Repr

def menu : List Order := [.given,.reversed,.frequent]

def rearrange (vs base : List UInt64) : Order → List UInt64
  | .given => base
  | .reversed => base.reverse
  | .frequent =>
    let weights := base.map (fun v => (v,vs.count v))
    (weights.mergeSort fun a b => a.2 ≥ b.2).map Prod.fst

theorem reorders (vs base : List UInt64) (o : Order) : (rearrange vs base o).Perm base := by
  cases o with
  | given => exact List.Perm.refl _
  | reversed => exact List.reverse_perm _
  | frequent =>
    let weights := base.map (fun v => (v,vs.count v))
    have h := (List.mergeSort_perm weights (fun a b => a.2 ≥ b.2)).map Prod.fst
    simpa [rearrange,weights,List.map_map,Function.comp_def] using h

theorem legal {vs base : List UInt64} (ok : Represents base vs) (o : Order) :
    Represents (rearrange vs base o) vs := permuted ok (reorders ..)

theorem widthConstant {vs base : List UInt64} (ok : Represents base vs) (o : Order) :
    Narrow.width (ranks (rearrange vs base o) vs) = Narrow.width (ranks base vs) := by
  rw [widthEq (legal ok o),widthEq ok,(reorders ..).length_eq]

theorem boundWidth {a b : List UInt64} (perm : a.Perm b) (w : Nat) :
    Narrow.width (a.map UInt64.toNat) ≤ w ↔ Narrow.width (b.map UInt64.toNat) ≤ w := by
  rw [Narrow.minimum,Narrow.minimum]
  have h := perm.map UInt64.toNat
  exact ⟨fun all x mem => all x (h.mem_iff.mpr mem),fun all x mem => all x (h.mem_iff.mp mem)⟩

theorem maskCharge {a b : List UInt64} (perm : a.Perm b) :
    Page.charge (a.map UInt64.toNat) = Page.charge (b.map UInt64.toNat) := by
  have h := Nat.le_antisymm ((boundWidth perm _).mpr (Nat.le_refl _))
    ((boundWidth perm _).mp (Nat.le_refl _))
  simp only [Page.charge,h,List.length_map,perm.length_eq]

end RCompress.Brotli.Snapshots.Page
