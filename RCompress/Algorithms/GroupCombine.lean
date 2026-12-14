import RCompress.Cost.GroupMinimum

namespace RCompress.Brotli.Common

def combine (u v : BitVec 68) := encode ((expand u).merge (expand v))

theorem repack {x : Test} (ok : x.Bounded) : (expand (encode x)).Bounded := by
  rw [exact ok]
  exact ⟨Nat.lt_of_le_of_lt (Test.bound x.maximum.1) ok.1,ok.2⟩

theorem combine_exact {x y : Test} (a : x.Bounded) (b : y.Bounded) :
    combine (encode x) (encode y) = encode (x.merge y) := by
  have eq (c : Nat) :
      ((expand (encode x)).merge (expand (encode y))).admit c = (x.merge y).admit c := by
    apply Bool.eq_iff_iff.mpr
    rw [Test.admit_merge,Test.admit_merge,exact a,exact b,Test.normalize,Test.normalize]
  have max_eq : ((expand (encode x)).merge (expand (encode y))).last = (x.merge y).last := by
    let z := (expand (encode x)).merge (expand (encode y))
    apply Nat.le_antisymm
    · apply (x.merge y).maximum.2
      rw [← eq];exact z.maximum.1
    · apply z.maximum.2
      rw [eq];exact (x.merge y).maximum.1
  have same : ((expand (encode x)).merge (expand (encode y))).interior = (x.merge y).interior := by
    rw [exact a,exact b];rfl
  rw [combine,encode.eq_def,encode.eq_def (x.merge y)]
  rw [max_eq,same]

theorem grouped {d : Nat} {xs ys : List Client} (ok : Valid d xs) (other : Valid d ys)
    (cap : d < 2^62) :
    combine (encode (gather d xs)) (encode (gather d ys)) = encode (gather d (xs++ys)) := by
  rw [fold,fold,fold,combine_exact (bounded ok cap) (bounded other cap),batch]

end RCompress.Brotli.Common
