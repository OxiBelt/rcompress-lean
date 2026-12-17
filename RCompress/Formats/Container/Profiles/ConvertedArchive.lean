import RCompress.Formats.Container.Profiles.PolicySeparation
import RCompress.Formats.Container.Profiles.OneConvention
import RCompress.Formats.Container.Profiles.ShiftedClosing
import RCompress.Formats.Container.Archive

namespace RCompress.Container.Profiles

def switched (p : Policy) := under p (reverseProfile p.profile)

theorem undo (p : Policy) : switched (switched p) = p := by
  unfold switched under
  simp only [involution]

theorem extractEq (p : Policy) (s : Brotli.Standard) (k : Nat) (xs : Bytes) :
    extract (switched p) s k (convert xs) = extract p s k xs := by
  rw [extract,extract,switched]
  change ((Container.inspect (reverseProfile p.profile) (convert xs)).bind _) = _
  rw [inspectFlip]
  cases Container.inspect p.profile xs with
  | none => rfl
  | some f =>
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,executeEq,
      (unchangedPositions f).1]

theorem representsIff {p : Policy} {s : Brotli.Standard} {k : Nat} {xs : Bytes} {a : Archive} :
    Represents (switched p) s k (convert xs) a ↔ Represents p s k xs a := by
  rw [← extract_iff,extractEq,extract_iff]

theorem sameConvention {p q : Policy} {s t : Brotli.Standard} {k j : Nat}
    {xs : Bytes} {a b : Archive}
    (left : Represents p s k xs a) (right : Represents q t j xs b) :
    p.profile.convention = q.profile.convention := by
  obtain ⟨_,_,_,one,_⟩ := left
  obtain ⟨_,_,_,two,_⟩ := right
  exact conventionUnique one two

theorem exclusive {p : Policy} {s : Brotli.Standard} {k : Nat}
    {xs : Bytes} {a : Archive} (ok : Represents p s k xs a) (j : Nat) :
    extract (switched p) s j xs = none := by
  cases hit : extract (switched p) s j xs with
  | none => rfl
  | some b =>
    have same := sameConvention ok (extract_iff.mp hit)
    change p.profile.convention = opposite p.profile.convention at same
    cases c : p.profile.convention <;> simp [c,opposite] at same

end RCompress.Container.Profiles
