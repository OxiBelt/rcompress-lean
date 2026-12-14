import RCompress.Checksum.PrefixLaw
import RCompress.Formats.Deflate.WirePath

namespace RCompress.Deflate.Detach
open LZ

def one (h : Bytes) : List Token → Bytes
  | [] => []
  | .lit b::_ => [b]
  | .copy d _::_ => periodic h d 1

def preview (h : Bytes) : List Token → Bytes
  | [] => []
  | .lit b::ts => b :: one (h++[b]) ts
  | .copy d _::_ => periodic h d 2

variable {h x out : Bytes} {ts : List Token} {d n : Nat}

theorem front (ok : Expands limits h ts x) : one h ts = x.take 1 := by
  cases ok with
  | nil => rfl
  | @cons _ t _ a xs head more =>
    have pos := head.positive
    rw [List.take_append_of_le_length pos]
    cases t with
    | lit b => rw [show a = [b] from head];rfl
    | copy => exact (head.2.2.first pos).symm

theorem firstTwo (ok : Expands limits h ts x) : preview h ts = x.take 2 := by
  cases ok with
  | nil => rfl
  | @cons _ t _ a xs head more =>
    cases t with
    | lit b =>
      have eq : a = [b] := head
      subst a
      rw [preview,front more];rfl
    | copy d n =>
      have least : 3 ≤ n := head.1.2.2.1
      have len : a.length = n := head.2.1
      have fit : 2 ≤ a.length := by omega
      rw [List.take_append_of_le_length fit]
      exact (head.2.2.first fit).symm

theorem split (ok : Copy h d x) (n : Nat) :
    Copy (h++x.take n) d (x.drop n) := by
  refine ⟨ok.1,by have := ok.2.1;rw [List.length_append];omega,?_⟩
  intro i inside
  rw [List.length_drop] at inside
  have bound := ok.2.1
  rw [List.getElem?_drop,ok.2.2 _ (by omega),List.append_assoc,List.take_append_drop,
    List.length_append,List.length_take,Nat.min_eq_left (by omega)]
  congr 1;omega

theorem localCopy {g : Bytes} (ok : Copy (h++g) d x) (fit : d ≤ g.length) :
    Copy g d x := by
  have retained := (copy_retain (Nat.le_refl d)).mpr ok
  have eq : retain d (h++g) = retain d g := by
    rw [retain,List.length_append,show h.length+g.length-d = h.length+(g.length-d) by omega,
      List.drop_append]
    rw [List.drop_eq_nil_of_le (by omega),List.nil_append,Nat.add_sub_cancel_left]
    rfl
  rw [eq] at retained
  exact (copy_retain (Nat.le_refl d)).mp retained

end RCompress.Deflate.Detach
