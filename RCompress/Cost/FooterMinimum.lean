import RCompress.Experiments.FooterPairs

namespace RCompress.Container.Footer
open Pairs

abbrev Algorithm := Nat → Bytes → Option (Footer × Nat)

def Validates (k : Nat) :=
  ∃ read : Algorithm, ∀ xs : Bytes, read xs.length (xs.reverse.take k) = locateEnd xs.toArray

def Recovers (k : Nat) (s : Brotli.Standard) :=
  ∃ read : Algorithm, ∀ (xs : Bytes) limit output f n,
    unpack {} s limit xs = some output → Suffix f n xs →
    read xs.length (xs.reverse.take k) = some (f,n)

theorem fewer {a b : Bytes} {k n : Nat} (le : k ≤ n)
    (eq : a.take n = b.take n) : a.take k = b.take k := by
  have small := congrArg (List.take k) eq
  simpa only [List.take_take,Nat.min_eq_left le] using small

theorem validates {k : Nat} : Validates k ↔ 28 ≤ k := by
  constructor
  · rintro ⟨read,exactRead⟩
    by_cases enough : 28 ≤ k
    · exact enough
    have a := exactRead first
    have b := exactRead invalid
    rw [collision.1,fewer (by omega : k ≤ 27) collision.2.2.2.2,local_results.1] at a
    rw [collision.2.2.1,local_results.2.2] at b
    rw [b] at a
    contradiction
  · intro enough
    refine ⟨fun _ xs => backward (xs.take 28),?_⟩
    intro xs
    simp only [locateEnd,samples,List.take_take,Nat.min_eq_left enough]

theorem recovers (s : Brotli.Standard) {k : Nat} : Recovers k s ↔ 27 ≤ k := by
  constructor
  · rintro ⟨read,exactRead⟩
    by_cases enough : 27 ≤ k
    · exact enough
    have one : Suffix empty 28 first := by
      simpa only [List.toList_toArray] using indexed.mp local_results.1
    have two : Suffix empty 27 second := by
      simpa only [List.toList_toArray] using indexed.mp local_results.2.1
    have a := exactRead first 0 _ _ _ (accepted s).1 one
    have b := exactRead second 0 _ _ _ (accepted s).2 two
    rw [collision.1,fewer (by omega : k ≤ 26) collision.2.2.2.1] at a
    rw [collision.2.1] at b
    rw [b] at a
    contradiction
  · intro enough
    refine ⟨fun _ xs => backward (xs.take 27++[147]),?_⟩
    intro xs limit output f n _ ok
    have hit := promised (a := xs.toArray) (by simpa only [List.toList_toArray] using ok :
      Suffix f n xs.toArray.toList)
    simpa only [inferEnd,samples,List.toList_toArray,List.take_take,Nat.min_eq_left enough] using hit

end RCompress.Container.Footer
