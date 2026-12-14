import RCompress.Algorithms.PatchPolicy
import RCompress.Cost.FlagSize

namespace RCompress.Deflate.Splice.Patch
open Wire Align

/-- The useful bit count and the final BFINAL address. -/
structure Mark where
  bits : Nat
  last : Nat
  deriving Repr, BEq

def scan (pos : Nat) : List Piece → Mark
  | [] => ⟨pos,pos⟩
  | a::xs =>
    let n := pos+a.span pos
    if xs.isEmpty then ⟨n,pos⟩ else scan n xs

theorem scan_eq (pos : Nat) (xs : List Piece) :
    scan pos xs = ⟨endAt pos xs,flag pos xs⟩ := by
  induction xs generalizing pos with
  | nil => rfl
  | cons a xs ih =>
    rw [scan,flag,cons]
    cases xs with
    | nil => rfl
    | cons => exact ih _

def compressed (p : Nat) (h : Bits) (m : Pad.Method) :=
  match m with
  | .tree =>
    let v := Pad.hint h
    let e := Filler.choose p
    (Filler.left v e).bits ++ (Filler.right v e).bits
  | _ => before p (Pad.code p h m)

theorem compress_eq (p : Nat) (h : Bits) (m : Pad.Method) :
    compressed p h m = before p (Pad.code p h m) := by
  cases m with
  | tree =>
    rw [compressed,Filler.same,Pad.code,before,before,List.append_nil]
    rfl
  | _ => rfl

def fields (p cap edits : Nat) (h : Bits) : Option Bits :=
  if edits = 0 then none
  else if edits = 1 then (Pad.pick p cap h).map (compressed p h)
  else (Align.select p cap).map fun a => before p (pieces p a)

theorem fields_eq (p cap edits : Nat) (h : Bits) :
    fields p cap edits h = (policy p cap edits h).map (before p) := by
  simp only [fields,policy]
  split
  next => rfl
  next =>
    split
    · simp only [Option.map_map,Function.comp_def,show compressed p h =
        (fun m => before p (Pad.code p h m)) from funext (compress_eq p h)]
    · simp only [Option.map_map,Function.comp_def]

/-- Supply a validated mark for this exact buffer. Inspect one
    optional partial byte, then one flag byte on success. -/
def issue (src : Array UInt8) (m : Mark) (cap edits : Nat) := do
  let b := view src m.bits
  let extra ← fields m.bits cap edits (b.drop (m.bits%8))
  return combine src m.last m.bits b extra

variable {orig : Bytes} {xs : List Piece} {h : Bits}

theorem issues (loc : Located orig xs h) (cap edits : Nat) :
    issue orig.toArray (scan 0 xs) cap edits =
      (policy (endAt 0 xs) cap edits h).map (render orig.toArray xs) := by
  have eq : (view orig.toArray (endAt 0 xs)).drop (endAt 0 xs%8) = h := (parts loc).2
  rw [scan_eq]
  simp only [issue,eq,fields_eq,Option.bind_eq_bind]
  cases value : policy (endAt 0 xs) cap edits h with
  | none => rfl
  | some ps =>
    rw [Option.map_some,Option.bind_some,Option.pure_def,Option.map_some,render,position,end_eq];rfl

end RCompress.Deflate.Splice.Patch
