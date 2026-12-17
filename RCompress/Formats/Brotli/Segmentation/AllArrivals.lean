import RCompress.Formats.Brotli.Segmentation.FourOctetClass

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

def mark (xs : List Bool) (i : Nat) := if xs[i]?.getD false then 1 else 0

def row (xs : List Bool) := encode 2 (mark xs) 4

def unpack (c : Nat) := List.ofFn fun i : Fin 4 => decide (digit 2 c i.val = 1)

theorem markBound (xs : List Bool) : Bounded 2 (mark xs) 4 := by
  intro i _
  unfold mark;split <;> decide

theorem nibble {xs : List Bool} (len : xs.length = 4) : unpack (row xs) = xs := by
  apply List.ext_getElem
  · rw [unpack,List.length_ofFn,len]
  · intro i h lt
    have fit : i < 4 := by omega
    simp only [unpack,List.getElem_ofFn,row,Segment.read (markBound xs) fit,
      mark,List.getElem?_eq_getElem lt,Option.getD_some]
    cases xs[i] <;> rfl

def sector (op : Rewrite) (xs : Bytes) :=
  encode 16 (fun q => row (flags op q xs)) (Segment.width op)

theorem sectorDigits (op : Rewrite) (xs : Bytes) :
    Bounded 16 (fun q => row (flags op q xs)) (Segment.width op) :=
  fun _ _ => Segment.limit (markBound _)

theorem sectorBound (op : Rewrite) (xs : Bytes) : sector op xs < 16^Segment.width op :=
  Segment.limit (sectorDigits op xs)

def masks (xs : Bytes) := sector .ferment xs+4096*sector (.shift 0) xs

def portion (c : Nat) : Rewrite → Nat
  | .shift _ => c/4096
  | .ferment => c%4096

def inside (c : Nat) (op : Rewrite) (q : Nat) := unpack (digit 16 (portion c op) q)

theorem shiftEq (p : Nat) (xs : Bytes) (q : Nat) :
    flags (.shift p) q xs = flags (.shift 0) q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rw [flags,flags,ih]
    rfl

theorem factor (op : Rewrite) (xs : Bytes) : portion (masks xs) op = sector op xs := by
  have h : sector .ferment xs < 4096 := sectorBound .ferment xs
  cases op with
  | ferment => rw [portion,masks,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  | shift p =>
    rw [portion,masks,Nat.add_mul_div_left _ _ (by decide : 0 < 4096),Nat.div_eq_of_lt h,
      Nat.zero_add]
    simp only [sector,shiftEq p,Segment.width]

theorem interior {xs : Bytes} (len : xs.length = 4) (op : Rewrite)
    {q : Nat} (lo : q < Segment.width op) :
    inside (masks xs) op q = flags op q xs := by
  rw [inside,factor,sector,Segment.read (sectorDigits op xs) lo,nibble (by simp [len])]

theorem capacity (xs : Bytes) : masks xs < 2^28 := by
  have a : sector .ferment xs < 4096 := sectorBound .ferment xs
  have b : sector (.shift 0) xs < 65536 := sectorBound (.shift 0) xs
  unfold masks;omega

end Tile

end RCompress.Brotli.Segment
