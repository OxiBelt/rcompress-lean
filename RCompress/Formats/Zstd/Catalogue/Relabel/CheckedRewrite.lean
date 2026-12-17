import RCompress.Formats.Zstd.Catalogue.Relabel.PrefixRewrite
import RCompress.Formats.Zstd.Catalogue.Relabel.RelabelFrame

namespace RCompress.Zstd.Catalogue.Relabel

def Allowed (p q : Policy) (k id : Nat) (xs out : Bytes) :=
  id < 2^32 ∧ ∃ h bs cs, FrameSpec (.standard h bs cs) xs ∧
    FrameOutput p (.standard h bs cs) out ∧ out.length ≤ k ∧ h.window ≤ q.maxWindow ∧
    Equivalent p q h.dictionary id

def preflight (p q : Policy) (k id : Nat) (xs : Bytes) : Option Bytes := do
  if id < 2^32 then
    let (.standard h bs cs,[]) ← readFrame xs | none
    if h.window ≤ q.maxWindow ∧ compatible p q h.dictionary id then
      decodeFrame p k (.standard h bs cs)
    else none
  else none

def checked (p q : Policy) (k id : Nat) (xs : Bytes) : Option Bytes := do
  let _ ← preflight p q k id xs
  patch id xs

variable {p q : Policy} {k id : Nat} {xs out : Bytes}

theorem whole {f : Frame} : readFrame xs = some (f,[]) ↔ FrameSpec f xs := by
  rw [frame_iff]
  simp

theorem preflightIff : preflight p q k id xs = some out ↔ Allowed p q k id xs out := by
  constructor
  · intro done
    rw [preflight] at done
    split at done
    next cap =>
      obtain ⟨⟨f,tail⟩,got,payload⟩ := Option.bind_eq_some_iff.mp done
      cases f with
      | skip => cases payload
      | standard h bs cs =>
        cases tail with
        | cons => cases payload
        | nil =>
          dsimp only at payload
          split at payload
          next yes =>
            have valid := (frame_exact p ..).mp payload
            exact ⟨cap,h,bs,cs,whole.mp got,valid.1,valid.2,yes.1,(compatibleIff ..).mp yes.2⟩
          next => contradiction
    next => contradiction
  · rintro ⟨cap,h,bs,cs,wire,result,credit,win,eq⟩
    have same := (compatibleIff ..).mpr eq
    simp [preflight,cap,whole.mpr wire,win,same,frame_exact p _ _ _,result,credit]

theorem checkedIff {ys : Bytes} : checked p q k id xs = some ys ↔
    (∃ out, Allowed p q k id xs out) ∧ patch id xs = some ys := by
  rw [checked,Option.bind_eq_bind,Option.bind_eq_some_iff]
  simp only [preflightIff]
  grind

theorem checkedSound {ys : Bytes} (hit : checked p q k id xs = some ys) :
    ∃ h bs cs, ∃ out : Bytes, FrameSpec (.standard h bs cs) xs ∧
      FrameSpec (.standard (rename h id) bs cs) ys ∧ out.length ≤ k ∧
      FrameOutput p (.standard h bs cs) out ∧
      FrameOutput q (.standard (rename h id) bs cs) out ∧
      ys.length + Dict.price h.dictionary ≤ xs.length + charge id := by
  obtain ⟨⟨out,cap,h,bs,cs,wire,run,budget,win,eq⟩,patched⟩ := checkedIff.mp hit
  obtain ⟨z,got,form,space⟩ := reframe wire cap
  cases Option.some.inj (got.symm.trans patched)
  exact ⟨_,_,_,_,wire,form,budget,run,preserve eq win run,space⟩

theorem checkedComplete (ok : Allowed p q k id xs out) :
    ∃ ys, checked p q k id xs = some ys := by
  have saved := ok
  obtain ⟨cap,_,_,_,wire,_⟩ := ok
  obtain ⟨ys,got,_⟩ := reframe wire cap
  exact ⟨_,checkedIff.mpr ⟨⟨out,saved⟩,got⟩⟩

end RCompress.Zstd.Catalogue.Relabel
