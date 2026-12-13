import RCompress.Formats.Deflate.InspectGzip
import RCompress.Formats.Zlib

namespace RCompress.Deflate.Inspect
open Wire

def preset (supplied : Option Bytes) (flag : Bool) := if flag then supplied else none

def bodyFor (h : Zlib.Header) (supplied : Option Bytes) (v : Data) (raw : Bytes) :=
  h.bytes ++ Zlib.dictID (preset supplied h.preset) ++ raw ++ big 4 v.adler

def zlib (supplied : Option Bytes) (refill k : Nat) (bs : Bytes) :
    Option (Part Zlib.Header × Bytes) := do
  let (h,r) ← Zlib.Header.read bs
  let (history,r) ← Zlib.readSeed supplied h.preset r
  let (v,body,r) ← payload .complete refill h.window history k r
  let (a,t) ← readBig 4 r
  if a = v.adler then return (⟨h,v,body⟩,t) else none

variable {supplied : Option Bytes} {h : Zlib.Header} {flag : Bool}
    {history id bs body tail xs : Bytes} {v : Data} {k refill : Nat}

theorem seed_iff :
    Zlib.Seed supplied flag history id ↔ (flag → supplied.isSome) ∧
    history = (preset supplied flag).getD [] ∧ id = Zlib.dictID (preset supplied flag) := by
  constructor
  · intro ok
    cases ok with
    | bare => simp [preset,Zlib.dictID]
    | dict present field =>
      subst supplied
      obtain ⟨_,rfl⟩ := beField_iff.mp field
      simp [preset,Zlib.dictID,Adler.checksum_eq]
  · rintro ⟨present,rfl,rfl⟩
    cases flag with
    | false => exact .bare
    | true =>
      cases supplied with
      | none => simp at present
      | some d =>
        apply Zlib.Seed.dict rfl
        simp only [preset,↓reduceIte,Zlib.dictID,Adler.checksum_eq]
        exact beField_iff.mpr ⟨Adler.digest_bound _,rfl⟩

theorem zlib_iff :
    zlib supplied refill k bs = some (⟨h,v,body⟩,tail) ↔
      h.Valid ∧ (h.preset → supplied.isSome) ∧ bs = bodyFor h supplied v body ++ tail ∧
      ∃ xs, Stream .complete h.window (preset supplied h.preset |>.getD []) xs body ∧
        xs.length ≤ k ∧ data xs = v := by
  constructor
  · intro hit
    simp only [zlib,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Zlib.Header.read_iff,
      Zlib.seed_iff,seed_iff,payload_iff,readBig_iff] at hit
    obtain ⟨_,_,⟨valid,rfl⟩,_,_,⟨_,⟨seed,rfl,rfl⟩,rfl⟩,
      _,_,_,⟨rfl,xs,wire,le,rfl⟩,_,_,⟨_,rfl⟩,last⟩ := hit
    split at last
    next good =>
      cases last
      subst_vars
      exact ⟨valid,seed,by simp [bodyFor],_,wire,le,rfl⟩
    next => contradiction
  · rintro ⟨valid,seed,rfl,xs,wire,limit,rfl⟩
    have a (r : Bytes) := Zlib.Header.read_bytes valid r
    let dict := preset supplied h.preset
    have b (r : Bytes) :=
      (Zlib.seed_iff (supplied := supplied) (flag := h.preset) (dict := dict.getD [])
        (xs := Zlib.dictID dict++r) (rest := r)).mpr
        ⟨_,seed_iff.mpr ⟨seed,rfl,rfl⟩,rfl⟩
    have c (r : Bytes) := (payload_iff (rule := .complete) (refill := refill) (w := h.window)
      (h := dict.getD []) (k := k) (bs := body++r) (field := body) (tail := r)
      (result := data xs)).mpr ⟨rfl,_,wire,limit,rfl⟩
    have fit : (data xs).adler < 2^(8*4) := Adler.digest_bound xs
    simp only [dict] at b c
    simp [zlib,bodyFor,a,b,c,readBig_emit fit]

theorem fromZlib (valid : Zlib.Stream supplied xs bs) (le : xs.length ≤ k)
    (refill : Nat) (tail : Bytes) :
    ∃ h body, zlib supplied refill k (bs++tail) = some (⟨h,data xs,body⟩,tail) := by
  cases valid with
  | @data h seed history raw sum head dict deflated field =>
    obtain ⟨sup,rfl,rfl⟩ := seed_iff.mp dict
    obtain ⟨_,rfl⟩ := beField_iff.mp field
    exact ⟨h,raw,zlib_iff.mpr ⟨head,sup,rfl,_,deflated,le,rfl⟩⟩

theorem emitZlib (valid : h.Valid) (dict : h.preset → supplied.isSome)
    (wire : Stream .complete h.window (preset supplied h.preset |>.getD []) xs body) :
    Zlib.Stream supplied xs (bodyFor h supplied (data xs) body) :=
  .data valid (seed_iff.mpr ⟨dict,rfl,rfl⟩) wire (beField_iff.mpr ⟨Adler.digest_bound xs,rfl⟩)

end RCompress.Deflate.Inspect
