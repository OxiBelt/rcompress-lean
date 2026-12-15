import RCompress.Cost.GapArea

namespace RCompress.Deflate.Describe.Number.Cache

def Limit (f : Curve) :=
  ∃ w z, Regular w z f ∧ w ≤ 318 ∧ w+z ≤ 319

variable {f : Curve} {a b c i : Nat}

theorem fits {r s d : Nat} (x : r ≤ 7) (y : s ≤ 7) (z : d ≤ 7)
    {bk : Dynamic.Books} (count : Dynamic.CountsOK bk) :
    Limit (column r s d (Joint.group (batches (Joint.input bk)) 0)) :=
  ⟨_,_,schedule x y z _,(range count).2,(range count).1⟩

theorem Limit.bounds (ok : Limit f) (first : f 1 = some a) (next : f 2 = some b) :
    b-a ≤ 26 ∧ 8*(b-a) ≤ a ∧ a+69*(b-a) ≤ 2226 := by
  obtain ⟨w,z,shape,width,gap⟩ := ok
  have := shape.first _ _ first next
  omega

theorem Limit.base (ok : Limit f) (hit : f 0 = some a) : a ≤ 2226 := by
  obtain ⟨w,z,shape,width,_⟩ := ok
  have := shape.absent _ hit;omega

theorem Limit.exists_value (ok : Limit f) (first : f 1 = some a)
    (lo : 1 ≤ i) (hi : i ≤ 7) : ∃ v, f i = some v := by
  obtain ⟨_,_,shape,_⟩ := ok
  have eq := shape.uniform _ lo hi
  rw [first] at eq
  cases h : f i with
  | none => rw [h] at eq;contradiction
  | some v => exact ⟨_,rfl⟩

theorem Limit.step (ok : Limit f) (lo : 1 ≤ i) (hi : i ≤ 5)
    (left : f i = some a) (mid : f (i+1) = some b) (right : f (i+2) = some c) :
    c-b ≤ b-a := by
  obtain ⟨_,_,shape,_⟩ := ok
  have := shape.concave i lo hi _ _ _ left mid right
  omega

end RCompress.Deflate.Describe.Number.Cache
