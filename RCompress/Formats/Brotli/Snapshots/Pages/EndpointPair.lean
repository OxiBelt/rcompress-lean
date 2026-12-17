import RCompress.Formats.Brotli.Snapshots.Pages.ReadConsecutive

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

namespace Ends

def Fields.combined (a : Fields) (j : Nat) :=
  if j = 0 then (0,a.index.get 0)
  else
    let r := adjacent a.index (j-1)
    (a.units*r.1,r.2-r.1)

def Fields.lookup (a : Fields) (i : Nat) : Option Nat :=
  if i < a.count then
    let p := 8*a.units
    let h := a.combined (i/p)
    if h.2 = 0 then some 0
    else some (IndexBits.fetch a.data (8*h.1+h.2*(i%p)) h.2)
  else none

theorem sameHeader {u : Nat} {xs : List Nat} {j : Nat} (hit : j < amount (8*u) xs.length) :
    (build u xs).combined j = (build u xs).readHeader j := by
  cases j with
  | zero => simp [Fields.combined,Fields.readHeader,point]
  | succ j =>
    have len : j+1 < (marks (widths (8*u) xs)).length := by rwa [length,extent]
    have lo : j < (marks (widths (8*u) xs)).length := by omega
    simp only [Fields.combined,Fields.readHeader,indexOf,point,Nat.succ_ne_zero,
      ↓reduceIte,Nat.add_sub_cancel,two _ len,Narrow.at_index lo,Narrow.at_index len]

theorem equivalent {u : Nat} (xs : List Nat) (i : Nat) :
    (build u xs).lookup i = (build u xs).get i := by
  have cnt : (build u xs).count = xs.length := rfl
  have p : (build u xs).units = u := rfl
  by_cases hit : i < xs.length
  · simp only [Fields.lookup,Fields.get,cnt,p,sameHeader (valid hit (8*u))]
  · simp [Fields.lookup,Fields.get,cnt,hit]

theorem exact {u : Nat} (pos : 0 < u) (xs : List Nat) (i : Nat) :
    (build u xs).lookup i = xs[i]? := by rw [equivalent,read pos]

end Ends

end RCompress.Brotli.Snapshots.Page
