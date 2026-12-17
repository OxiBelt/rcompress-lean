import RCompress.Formats.Brotli.Segmentation.BoundedCertificate

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

def exitBook := values Joint.paired
def markBook := values masks
def fingerprint (xs : Bytes) := Joint.paired xs*2^28+masks xs
def fullBook := values fingerprint

theorem fingerprintEq (xs ys : Bytes) :
    fingerprint xs = fingerprint ys ↔ signature xs = signature ys := by
  have a := capacity xs
  have b := capacity ys
  simp only [fingerprint,signature,Prod.mk.injEq]
  omega

theorem canonicalKey : Canonical fingerprint :=
  fun _ len => (fingerprintEq ..).mpr (paired _ len)

theorem count (f : Bytes → Nat) : (values f).length = (sorted f).length := by
  rw [sortedEq]
  exact (bag _).length_eq.symm


theorem realizable (i : Nat) :
    i ∈ exitBook ↔ i ∈ Joint.target 4 := by
  rw [Joint.solution]
  exact attainable (f := Joint.paired) (fun _ h => exitEq h) _

theorem equivalence :
    List.Perm exitBook (Joint.target 4) :=
  (List.perm_ext_iff_of_nodup (unique _) (noDuplicates _ _)).mpr realizable

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem markCount : markBook.length = 60 := by
  rw [markBook,count]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem pairCount : fullBook.length = 593 := by
  rw [fullBook,count]
  decide +kernel

theorem census :
    exitBook.length = 235 ∧ markBook.length = 60 ∧ fullBook.length = 593 := by
  refine ⟨?_,markCount,pairCount⟩
  rw [equivalence.length_eq,Joint.atLength (by decide)]
  rfl

end Tile

end RCompress.Brotli.Segment
