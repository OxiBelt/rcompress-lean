import RCompress.Core.PrefixRephase

namespace RCompress.Wire.FirstPad

theorem full (head tail : Bits) (aligned : head.length%8 = 0) :
    pack (head++tail) = pack head ++ pack tail := by
  rw [← pack_append,unpack_pack,align_already aligned]

theorem first_only (old fresh bs : Bits) (sameSize : fresh.length = old.length) :
    patch (pack (old++bs)) old.length (padding old.length) fresh = pack (fresh++bs) := by
  let rest := bs ++ zeros (old.length+bs.length)
  have laid : old ++ rest = align (old++bs) := by simp [rest,zeros,align]
  have other : fresh ++ rest = align (fresh++bs) := by simp [rest,zeros,align,sameSize]
  have eq : old.length + rest.length = (align (old++bs)).length :=
    by rw [← laid]; exact List.length_append.symm
  have enough : padding old.length ≤ rest.length :=
    padding_min (by rw [eq]; exact aligned _)
  let first := rest.take (padding old.length)
  let suffix := rest.drop (padding old.length)
  have len : first.length = padding old.length := List.length_take_of_le enough
  have join : first ++ suffix = rest := List.take_append_drop ..
  have fit : (old ++ first).length%8 = 0 := by
    rw [List.length_append,len,padding]
    omega
  have fit' : (fresh ++ first).length%8 = 0 := by simpa [sameSize] using fit
  have a : pack (old++bs) = pack (old++first) ++ pack suffix := by
    rw [← full _ _ fit,List.append_assoc,join,laid]
    rw [← unpack_pack,pack_unpack]
  have b : pack (fresh++bs) = pack (fresh++first) ++ pack suffix := by
    rw [← full _ _ fit',List.append_assoc,join,other]
    rw [← unpack_pack,pack_unpack]
  rw [a,← len,patch_prefix,b]

def work (old fresh n : Nat) := if fresh = old then padding old else n

def change (xs : Bytes) (old n : Nat) (fresh : Bits) :=
  patch xs old (work old fresh.length n) fresh

theorem change_eq {old bs : Bits} {cut : Option Nat} (ok : Fits old.length bs cut)
    (fresh : Bits) :
    change (pack (old++bs)) old.length (split cut bs) fresh =
      pack (fresh++adjust old.length fresh.length cut bs) := by
  rw [change,work]
  split
  next eq => rw [first_only _ _ _ eq,same ok (by rw [eq])]
  next => exact correct ok fresh

theorem work_same (n w : Nat) : extent w (work w w n) = (w+7)/8 := by
  simp [extent,work,padding]
  omega

end RCompress.Wire.FirstPad
