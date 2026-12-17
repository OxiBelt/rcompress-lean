import RCompress.Formats.Container.Profiles.WireInvolution

namespace RCompress.Container.Profiles

theorem checkFlip (p : Profile) (flags : UInt8) (cs : List Located) (n : Nat) :
    checkLayout (reverseProfile p) (toggle flags) cs n = checkLayout p flags cs n := by
  rw [checkLayout,checkLayout,meaning]
  rfl

theorem structureIff {p : Profile} {f : Frame} {xs : Bytes} :
    Structure (reverseProfile p) (change f) (convert xs) ↔ Structure p f xs := by
  rw [Structure,Structure,syntaxIff,← layout_iff,← layout_iff,
    (unchangedPositions f).1,(sizes xs).1]
  exact and_congr_right fun _ => (congrArg (· = true) (checkFlip p f.flags f.entries xs.length)).to_iff

theorem inspectFlip (p : Profile) (xs : Bytes) :
    Container.inspect (reverseProfile p) (convert xs) = (Container.inspect p xs).map change := by
  apply Option.ext
  intro g
  rw [inspect_iff,Option.map_eq_some_iff]
  constructor
  · intro ok
    have old := structureIff (p := p) (f := change g) (xs := xs)
    rw [again] at old
    exact ⟨change g,inspect_iff.mpr (old.mp ok),again _⟩
  · rintro ⟨f,hit,rfl⟩
    exact structureIff.mpr (inspect_iff.mp hit)

end RCompress.Container.Profiles
