import RCompress.Formats.Zstd.Dictionary

namespace RCompress.Zstd.Catalogue

/-- A raw buffer has no internal number. Its label below is supplied by
    the caller. A formatted file must provide its own nonzero label. -/
inductive Source where
  | raw (external : Nat) (bytes : Bytes)
  | formatted (bytes : Bytes)
  deriving Repr,BEq,DecidableEq

def Source.image (rule : WindowRule) : Source → Option Dictionary
  | .raw label xs =>
    if label < 2^32 then (rawDictionary xs).map (fun d => {d with id := label}) else none
  | .formatted xs => readDictionary rule xs

def Describes (rule : WindowRule) : Source → Dictionary → Prop
  | .raw label xs, d => label < 2^32 ∧ 8 ≤ xs.length ∧ d = ⟨label,xs,noTracks⟩
  | .formatted xs, d => Formatted rule d xs

variable {rule : WindowRule} {src : Source} {d e : Dictionary}

theorem imageIff : Source.image rule src = some d ↔ Describes rule src d := by
  cases src with
  | formatted xs => exact dictionary_iff
  | raw label xs =>
    simp only [Source.image,Describes,rawDictionary]
    split
    · split <;> simp_all [eq_comm] <;> omega
    · simp_all;omega

theorem Describes.unique (a : Describes rule src d) (b : Describes rule src e) : d = e :=
  Option.some.inj ((imageIff.mpr a).symm.trans (imageIff.mpr b))

theorem Describes.bound (a : Describes rule src d) : d.id < 2^32 := by
  cases src with
  | raw label xs =>
    obtain ⟨lo,_,rfl⟩ := a
    exact lo
  | formatted xs =>
    change Formatted rule d xs at a
    cases a with
    | dict _ field => exact (Wire.leField_iff.mp field).1

theorem zeroRaw (xs : Bytes) (rule : WindowRule) :
    Source.image rule (.raw 0 xs) = rawDictionary xs := by
  simp only [Source.image,rawDictionary]
  split <;> split <;> simp_all

theorem noFormattedZero {xs : Bytes} (a : Describes rule (.formatted xs) d) : 0 < d.id := by
  change Formatted rule d xs at a
  cases a with
  | dict _ _ nonzero => exact nonzero

end RCompress.Zstd.Catalogue
