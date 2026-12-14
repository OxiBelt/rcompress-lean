import RCompress.Algorithms.PrefixLanes
import RCompress.Pipeline.Waves

namespace RCompress.Wire.FirstPad
open Zstd.Huffman.Fields

def groupsFrom (emit : Nat → UInt8) (start : Nat) : List Nat → Bytes
  | [] => []
  | n :: ns => (List.range' start n).map emit ++ groupsFrom emit (start+n) ns

theorem consecutive (emit : Nat → UInt8) (start : Nat) (ns : List Nat) :
    groupsFrom emit start ns = (List.range' start ns.sum).map emit := by
  induction ns generalizing start with
  | nil => simp [groupsFrom]
  | cons n ns ih => rw [groupsFrom,ih,← List.map_append,List.range'_append_1,List.sum_cons]

def tiles (data : Array UInt8) (old n : Nat) (fresh : Bits) (ns : List Nat) :=
  groupsFrom (lane data old n fresh) 0 ns

variable {data : Array UInt8} {old n : Nat} {ns : List Nat} {fresh : Bits}

theorem size_payload (fits : old+n ≤ 8*data.size) : (payload data old n).length = n := by
  rw [payload,List.length_take,List.length_drop,unpack_length,Array.length_toList]
  omega

theorem tiled (fits : old+n ≤ 8*data.size) (plan : ns.sum = extent fresh.length n) :
    tiles data old n fresh ns = pack (fresh++payload data old n) := by
  rw [tiles,consecutive,← List.range_eq_range',plan]
  apply List.ext_getElem
  · rw [List.length_map,List.length_range,size,size_payload fits]
  · intro i _ ok
    rw [List.getElem_map,List.getElem_range]
    exact lane_eq fits _ ok

theorem clipped (xs : Bytes) (old n : Nat) :
    ((unpack (xs.take (extent old n))).drop old).take n = payload xs.toArray old n := by
  rw [payload,List.toList_toArray,takeBytes,List.drop_take,List.take_take,
    Nat.min_eq_left (by unfold extent; omega)]

def indexed (data : Array UInt8) (old n : Nat) (fresh : Bits) (width : Nat) :=
  let span := work old fresh.length n
  let rounds := LZ.schedule width (extent fresh.length span)
  tiles data old span fresh rounds ++ data.toList.drop (extent old span)

theorem fits_input {head bs : Bits} {cut : Option Nat} (ok : Fits head.length bs cut)
    (fresh : Bits) :
    head.length+work head.length fresh.length (split cut bs) ≤ 8*(pack (head++bs)).toArray.size := by
  have le : split cut bs ≤ bs.length := by
    cases cut with
    | none => exact Nat.le_refl _
    | some x =>
      obtain ⟨pre,tail,len,rfl⟩ := ok
      simp only [split,Option.getD_some,List.length_append]
      omega
  rw [List.size_toArray,pack_length,List.length_append,work]
  unfold padding
  split <;> omega

theorem refinement (xs : Bytes) (w : Nat)
    (fits : old+work old fresh.length n ≤ 8*xs.toArray.size) :
    indexed xs.toArray old n fresh w = change xs old n fresh := by
  simp only [indexed,change,patch,clipped]
  rw [tiled fits (LZ.schedule_sum ..)]

theorem result {head bs : Bits} {cut : Option Nat} (ok : Fits head.length bs cut)
    (fresh : Bits) (w : Nat) :
    indexed (pack (head++bs)).toArray head.length (split cut bs) fresh w =
      pack (fresh++adjust head.length fresh.length cut bs) := by
  rw [refinement _ _ (fits_input ok _),change_eq ok]

/-- Optimality in the independent consecutive output-lane model.
    A lane emits one byte, and the reused suffix has zero emission cost. -/
theorem fewest {w n : Nat} (positive : 0 < w) (plan : LZ.Plan w n ns) :
    (LZ.schedule w n).length ≤ ns.length := by
  rw [LZ.schedule_length positive]
  exact plan.minimal positive

end RCompress.Wire.FirstPad
