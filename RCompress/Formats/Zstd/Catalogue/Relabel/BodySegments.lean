import RCompress.Formats.Zstd.Catalogue.Relabel.PrefixRewrite

import RCompress.Formats.Zstd.FrameFuel

namespace RCompress.Zstd.Catalogue.Relabel

open Retarget.Archive

abbrev Route := Nat → Nat

def move (f : Route) : Frame → Frame
  | .skip tag xs => .skip tag xs
  | .standard h bs cs => .standard (rename h (f h.dictionary)) bs cs

def fee (f : Route) : Frame → Nat
  | .skip .. => 0
  | .standard h _ _ => charge (f h.dictionary)

/-- Only the first header and the measured block and trailer lengths
    determine the portion to transmit. Keep the next frame separate. -/
def prefixBytes (f : Route) (frame : Frame) (xs : Bytes) : Bytes :=
  match frame with
  | .skip .. => keep frame xs
  | .standard h _ _ =>
    match peel xs with
    | none => []
    | some (raw,tail) => (retag raw (f h.dictionary)).bytes ++ tail.take (kept frame)

def FieldFits (f : Route) : Frame → Prop
  | .skip .. => True
  | .standard h _ _ => f h.dictionary < 2^32

variable {fr : Frame} {head : Bytes}

theorem firstFrame (f : Route) (ok : FrameSpec fr head) (cap : FieldFits f fr)
    (tail : Bytes) :
    FrameSpec (move f fr) (prefixBytes f fr (head++tail)) ∧
      (prefixBytes f fr (head++tail)).length + fee id fr ≤ head.length + fee f fr := by
  cases fr with
  | skip =>
    rw [prefixBytes,keep_skip ok]
    exact ⟨ok,Nat.le_refl _⟩
  | standard h bs cs =>
    cases ok with
    | @standard _ _ _ hdr data tr shape body trail =>
      obtain ⟨r,legal,rfl,rfl⟩ := header_shape.mp shape
      let dst := f r.dict
      have parsed : peel (r.bytes ++ data ++ tr ++ tail) = some (r,(data++tr)++tail) := by
        exact peelIff.mpr ⟨legal,by simp [List.append_assoc]⟩
      have width := block_size body
      have check := trailer_size trail
      rw [prefixBytes,parsed]
      dsimp only
      rw [kept,width,check,← List.length_append,List.take_left,← List.append_assoc]
      have header : HeaderSpec (rename r.meaning dst) (retag r dst).bytes :=
        header_shape.mpr ⟨_,valid legal cap,rfl,rfl⟩
      refine ⟨FrameSpec.standard header body trail,?_⟩
      have old : charge r.dict ≤ r.desc.dictBytes := Dict.idMinimum legal
      have new := difference r dst
      change ((retag r dst).bytes++data++tr).length + charge r.dict ≤ _ + charge dst
      simp only [List.length_append]
      omega

end RCompress.Zstd.Catalogue.Relabel
