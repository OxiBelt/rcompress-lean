import RCompress.Prefix.DualAlphabet

namespace RCompress.PrefixCode.Dual

variable {b price gap : Nat} {f target : Nat → Nat} {xs ls : List Nat}

theorem excess (stable : ∀ i ∈ xs, Stable b price (f i) (target i)) (once : xs.Nodup)
    (fit : Fits ls b) (live : Required ls xs) (over : mass b target xs = 2^b+gap) :
    weight f target xs + price * gap ≤ weight f (width ls) xs := by
  have h := lower stable once fit live
  rw [over,Nat.mul_add] at h
  omega

theorem full (stable : ∀ i ∈ xs, Stable b price (f i) (target i))
    (once : xs.Nodup) (fit : Fits ls b) (live : Required ls xs)
    (tight : mass b target xs = 2^b) :
    weight f target xs ≤ weight f (width ls) xs := by
  have h := lower stable once fit live
  rw [tight] at h;omega

theorem deficit (stable : ∀ i ∈ xs, Stable b price (f i) (target i)) (once : xs.Nodup)
    (fit : Fits ls b) (live : Required ls xs) (under : mass b target xs + gap = 2^b) :
    weight f target xs ≤ weight f (width ls) xs + price * gap := by
  have h := lower stable once fit live
  rw [← under,Nat.mul_add] at h
  omega

end RCompress.PrefixCode.Dual
