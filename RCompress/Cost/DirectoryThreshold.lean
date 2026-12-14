import RCompress.Algorithms.DirectoryGuard

namespace RCompress.Container.Access

variable {p : Policy} {s : Brotli.Standard} {k n : Nat} {a : Array UInt8} {archive : Archive}
  {frame : Frame}

theorem required (word : Encodes p s a.toList archive n)
    (structureOk : Structure p.profile frame a.toList) : n = declared frame.entries := by
  obtain ⟨fr,ok,cost⟩ := word.total
  have same : fr = frame := Option.some.inj ((inspect_iff.mpr ok).symm.trans (inspect_iff.mpr structureOk))
  rw [← same];exact cost

theorem sharp (word : Encodes p s a.toList archive n)
    (structureOk : Structure p.profile frame a.toList)
    (ending : p.profile.paddingAfterFooter = false) (index : (listed frame.entries).isSome = true)
    (brief : Bool) :
    allow p.profile brief k a = true ↔ extract p s k a.toList = some archive := by
  rw [threshold word,required word structureOk,allow,ite_eq_right (by simp [ending]),
    listing_exact ending structureOk]
  obtain ⟨_,present⟩ := Option.isSome_iff_exists.mp index
  simp [present,prices]

theorem without_directory (structureOk : Structure p.profile frame a.toList)
    (absent : listed frame.entries = none) (brief : Bool) :
    allow p.profile brief k a = true := by
  rw [allow]
  split
  next => rfl
  next no =>
    rw [listing_exact (by simpa using no : p.profile.paddingAfterFooter = false)
      structureOk,absent];rfl

end RCompress.Container.Access
