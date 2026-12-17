import RCompress.Formats.Brotli.Snapshots.Order.StableAddress
import RCompress.Formats.Brotli.Snapshots.Order.AlignedPages
import RCompress.Formats.Brotli.Snapshots.Pages.CombinedEndpoints

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

open Palette

variable {base vs : List UInt64} {order : List Nat} {u : Nat}

theorem priced (ok : Represents base vs) (perm : order.Perm (List.range base.length)) (u : Nat) :
    (Page.Ends.table u (arrange base order) vs).bytes =
      Page.Ends.quote u (rank order (ranks base vs)) + Page.charge (base.map UInt64.toNat) := by
  rw [Page.Ends.stored,rankEq ok perm,Page.maskCharge (shuffled perm)]

def Minimum (u : Nat) (vs : List UInt64) (result : Page.Ends.Compressed) :=
  (∀ i : Nat, result.lookup i = vs[i]?) ∧
  (∀ other, Represents other vs → result.bytes ≤ (Page.Ends.table u other vs).bytes)

theorem all (ok : Represents base vs) (valid : order.Perm (List.range base.length))
    (best : ∀ xs, xs.Perm (List.range base.length) →
      Page.Ends.quote u (rank order (ranks base vs)) ≤ Page.Ends.quote u (rank xs (ranks base vs))) :
    Minimum u vs (Page.Ends.table u (arrange base order) vs) := by
  refine ⟨Page.Ends.recovered (mapped ok valid) _,?_⟩
  intro other h
  have perm := (List.perm_ext_iff_of_nodup h.1 ok.1).mpr (fun x => (h.2 x).trans (ok.2 x).symm)
  obtain ⟨xs,legal,rfl⟩ := exactSet ok.1 perm
  rw [priced ok valid,priced ok legal]
  exact Nat.add_le_add_right (best xs legal) _

theorem oneTable (ok : Represents base vs) : Minimum 0 vs (Page.Ends.table 0 base vs) := by
  refine ⟨Page.Ends.recovered ok _,?_⟩
  intro other h
  have perm := (List.perm_ext_iff_of_nodup h.1 ok.1).mpr (fun x => (h.2 x).trans (ok.2 x).symm)
  rw [Page.Ends.stored,Page.Ends.stored,Page.maskCharge perm]
  simp only [Page.Ends.quote,↓reduceIte,Page.charge,widthEq h,widthEq ok,perm.length_eq]
  simp [ranks]

theorem full (ok : Represents base vs) (pos : 0 < u) (aligned : vs.length%(8*u) = 0)
    {c : Cell} (got : synthesize base.length (Page.splitRows (8*u) (ranks base vs)) = some c) :
    Minimum u vs (Page.Ends.table u (arrange base c.rev.reverse) vs) := by
  have admittedRows := admitted (into ok) (by omega : 0 < 8*u)
  refine all ok (exact admittedRows got).1 ?_
  intro other h
  simp only [Page.Ends.quote,ite_eq_right (by omega : u ≠ 0)]
  exact exactBytes pos (into ok) (by simpa [ranks]) got h

end Pages

end RCompress.Brotli.Snapshots.OrderDP
