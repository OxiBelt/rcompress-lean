import RCompress.Formats.Zlib

namespace RCompress.Zlib.Preset
open Wire LZ

/-- Equality of the raw language and its outputs, quantified over all byte strings. -/
def Same (rule : Deflate.Dynamic.Rule) (w : Nat) (h g : Bytes) :=
  ∀ raw out, Deflate.Stream rule w h out raw ↔ Deflate.Stream rule w g out raw

/-- Position zero denotes distance one. Missing bytes are observable. -/
def slot (h : Bytes) (i : Nat) := h.reverse[i]?

variable {w v : Nat} {h g : Bytes} {rule : Deflate.Dynamic.Rule}

theorem visible (w : Nat) (h g : Bytes) :
    retain w h = retain w g ↔ ∀ i, i < w → slot h i = slot g i := by
  have eq (x : Bytes) : (retain w x).reverse = x.reverse.take w := List.take_reverse.symm
  rw [←List.reverse_inj,eq,eq]
  constructor
  · intro same i hi
    have s := congrArg (fun a : Bytes => a[i]?) same
    simp only [List.getElem?_take,ite_eq_left hi] at s
    exact s
  · intro same
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take,List.getElem?_take]
    split
    next hi => exact same i hi
    next => rfl

theorem smaller (eq : retain w h = retain w g) (le : v ≤ w) :
    retain v h = retain v g :=
  (visible ..).mpr fun i lt => (visible ..).mp eq i (Nat.lt_of_lt_of_le lt le)

theorem observe (eq : retain w h = retain w g) (rule : Deflate.Dynamic.Rule) :
    Deflate.readStream rule w h = Deflate.readStream rule w g := by
  have e : Deflate.truncate w h = Deflate.truncate w g :=
    smaller eq (Nat.min_le_right ..)
  funext k raw
  rw [Deflate.readStream,Deflate.readStream,e]

theorem fromRead {raw out : Bytes} :
    Deflate.Stream rule w h out raw ↔
      Deflate.readStream rule w h out.length raw = some (out,[]) := by
  simp [Deflate.stream_iff]

theorem sufficient (eq : retain w h = retain w g) (rule : Deflate.Dynamic.Rule) :
    Same rule w h g := by
  intro raw out
  rw [fromRead,fromRead,observe eq rule]

end RCompress.Zlib.Preset
