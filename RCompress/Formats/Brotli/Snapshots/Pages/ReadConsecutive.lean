import RCompress.Formats.Brotli.Snapshots.Pages.ScaledReader
import RCompress.Core.Reservoir

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

namespace Ends

theorem combine (data : Array UInt8) {i u v : Nat}
    (ok : i+(u+v) ≤ 8*data.size) :
    IndexBits.fetch data i (u+v) = IndexBits.fetch data i u +
      2^u * IndexBits.fetch data (i+u) v := by
  have span : i+(u+v) ≤ (unpack data.toList).length := by simpa
  rw [IndexBits.exact _ span,IndexBits.exact _ (by omega : i+u ≤ _),
    IndexBits.exact _ (by omega : i+u+v ≤ _),List.take_add,List.drop_drop,value_append]
  have len : u ≤ ((unpack data.toList).drop i).length := by rw [List.length_drop];omega
  rw [List.length_take_of_le len]

def adjacent (a : Narrow.Segment) (i : Nat) :=
  let d := IndexBits.fetch a.bytes (a.stride*i) (a.stride+a.stride)
  (d%2^a.stride,d/2^a.stride)

theorem two (xs : List Nat) {i : Nat} (hit : i+1 < xs.length) :
    adjacent (compress xs) i = (xs[i],xs[i+1]) := by
  let a := compress xs
  have bound : a.stride*i+(a.stride+a.stride) ≤ 8*a.bytes.size := by
    rw [←Nat.add_assoc,←Nat.mul_succ]
    exact Page.room hit
  have pair := combine a.bytes bound
  rw [←Nat.mul_succ] at pair
  have h1 : a.get i = xs[i] := Narrow.at_index (by omega)
  have h2 : a.get (i+1) = xs[i+1] := Narrow.at_index hit
  unfold Narrow.Segment.get at h1 h2
  rw [h1,h2] at pair
  have lo : xs[i] < 2^a.stride := Narrow.fits (List.getElem_mem ..)
  change adjacent a i = _
  simp only [adjacent,pair,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt lo,Nat.zero_add]

end Ends

end RCompress.Brotli.Snapshots.Page
