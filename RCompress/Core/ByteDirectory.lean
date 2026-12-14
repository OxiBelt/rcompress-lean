import RCompress.Core.NarrowValues
import RCompress.Core.Bytes

namespace RCompress.Wire.Narrow

/-- Byte-addressed storage for resident band payloads. A directory
    item packs a two-byte payload start and an unsigned stride byte. -/
structure Flat where
  directory : Array UInt8
  data : Array UInt8

def join (segments : List Segment) : Bytes := segments.flatMap fun s => s.bytes.toList

def tag (start stride : Nat) := start + 65536*stride

def addresses (start : Nat) : List Segment → Bytes
  | [] => []
  | s :: ss => little 3 (tag start s.stride) ++ addresses (start+s.bytes.size) ss

def flatten (ss : List Segment) : Option Flat :=
  let bytes := join ss
  if bytes.length < 65536 ∧ ss.all (fun s => s.stride < 256) then
    some ⟨(addresses 0 ss).toArray,bytes.toArray⟩
  else none

def Flat.lookup (flat : Flat) (i j : Nat) :=
  let entry := IndexBits.fetch flat.directory (24*i) 24
  let start := entry%65536
  let width := entry/65536
  IndexBits.fetch flat.data (8*start + width*j) width

theorem relocate (pre suffixData : Bytes) (data : Array UInt8) (k w : Nat)
    (room : k+w ≤ 8*data.size) :
    IndexBits.fetch (pre ++ data.toList ++ suffixData).toArray (8*pre.length+k) w =
      IndexBits.fetch data k w := by
  have enough : 8*pre.length+k+w ≤
      (unpack (pre ++ data.toList ++ suffixData).toArray.toList).length := by
    simp only [unpack_length,List.length_append,Array.length_toList]
    omega
  have cap : k+w ≤ (unpack data.toList).length := by simpa using room
  rw [IndexBits.exact _ enough,IndexBits.exact _ cap,List.toList_toArray,
    unpack_append,unpack_append,List.append_assoc,← List.drop_drop,← unpack_length pre,
    List.drop_left,List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop];omega)]

theorem length_addresses (ss : List Segment) (start : Nat) :
    (addresses start ss).length = 3*ss.length := by
  induction ss generalizing start with
  | nil => rfl
  | cons s ss ih =>
    simp only [addresses,List.length_append,little_length,ih,List.length_cons]
    omega

theorem append (front back : List Segment) (start : Nat) :
    addresses start (front ++ back) = addresses start front ++ addresses (start+(join front).length) back := by
  induction front generalizing start with
  | nil => simp [addresses,join]
  | cons s ss ih =>
    rw [List.cons_append,addresses,ih,addresses,List.append_assoc]
    simp [join,Nat.add_assoc]

theorem field (pre post : Bytes) {n : Nat} (fit : n < 2^24) :
    IndexBits.fetch (pre ++ little 3 n ++ post).toArray (8*pre.length) 24 = n := by
  have core : IndexBits.fetch (little 3 n).toArray 0 24 = n := by
    rw [IndexBits.exact _ (by simp),List.toList_toArray,unpack_little,List.drop_zero,
      List.take_of_length_le (by simp),value_low fit]
  exact (relocate pre post (little 3 n).toArray 0 24 (by simp)).trans core

variable {ss : List Segment} {s : Segment} {flat : Flat} {i j : Nat}

theorem recover (packed : flatten ss = some flat) (hit : ss[i]? = some s)
    (room : s.stride*j+s.stride ≤ 8*s.bytes.size) : flat.lookup i j = s.get j := by
  simp only [flatten] at packed
  split at packed
  next ok =>
    cases packed
    obtain ⟨valid,atI⟩ := List.getElem?_eq_some_iff.mp hit
    have fit : s.stride < 256 := of_decide_eq_true (List.all_eq_true.mp ok.2 s (List.mem_of_getElem? hit))
    let a := ss.take i
    let z := ss.drop (i+1)
    have len : a.length = i := List.length_take_of_le (Nat.le_of_lt valid)
    have split : ss = a ++ s :: z := by
      rw [← atI,← List.drop_eq_getElem_cons valid]
      exact (List.take_append_drop ..).symm
    have data : join ss = join a ++ s.bytes.toList ++ join z := by
      conv => lhs; rw [split]
      simp [join]
    have le := ok.1
    rw [data,List.length_append,List.length_append] at le
    have tagFit : tag (join a).length s.stride < 2^24 := by unfold tag; omega
    have hdr : IndexBits.fetch (addresses 0 ss).toArray (24*i) 24 = tag (join a).length s.stride := by
      rw [split,append,Nat.zero_add,addresses,← List.append_assoc]
      have eq : 24*i = 8*(addresses 0 a).length := by rw [length_addresses,len]; omega
      rw [eq,field _ _ tagFit]
    rw [Flat.lookup,hdr,data]
    unfold tag
    have small : (join a).length < 65536 := by omega
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt small,Nat.zero_add]
    exact relocate _ _ _ _ _ room
  next => contradiction

end RCompress.Wire.Narrow
