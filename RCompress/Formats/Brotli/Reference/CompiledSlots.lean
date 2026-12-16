import RCompress.Formats.Brotli.Reference.ExactFileSizes

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Example

def wanted : Bytes := [65,65,65]
def shorter : Bytes := [0,0,0]

theorem exactLookup (cut : Bool) {id : Nat} (bound : id < fullCapacity) :
    (dict cut).get 4 id =
      some ((effect (cut && id/32768 == 254)).run
        (if id%32768 = 32767 then special else hidden)) := by
  have high : id/32768 < 255 := by unfold fullCapacity at bound;omega
  have low := Nat.mod_lt id (by decide : 0 < 32768)
  change (Dictionary.mk words.expand (ops cut).expand).get 4 id = _
  simp only [Dictionary.get,populationSize,show ¬ (32768 : Nat) = 0 by decide,↓reduceIte,
    entry cut high,Option.bind_eq_bind,Option.bind_some,rawWord _ low]
  rfl

theorem terminal (cut : Bool) :
    (dict cut).get 4 (fullCapacity-1) = some (if cut then wanted else special) := by
  rw [exactLookup _ (by decide)]
  cases cut <;> rfl

theorem originalSize {id : Nat} {xs : Bytes} (hit : (dict false).Ref 4 id xs) :
    xs.length = 4 := by
  have cap := Dictionary.available.mp ⟨_,hit⟩
  rw [slots] at cap
  have h := Dictionary.get_iff.mpr hit
  rw [exactLookup false cap] at h
  cases h
  split <;> rfl

theorem missing {id : Nat} (low : id < fullCapacity-1) :
    ¬ (dict true).Ref 4 id wanted := by
  intro ref
  have eq := Dictionary.get_iff.mpr ref
  rw [exactLookup _ (by omega : id < fullCapacity)] at eq
  by_cases last : id/32768 = 254
  · have no : id%32768 ≠ 32767 := by unfold fullCapacity at low;omega
    rw [last,ite_eq_right no] at eq
    contradiction
  · rw [show (id/32768 == 254) = false by simp [last]] at eq
    split at eq <;> contradiction

theorem notInOtherLength {n : Nat} (low : 4 ≤ n) (ne : n ≠ 4) (cut : Bool) :
    (dict cut).capacity n = 0 := by
  rw [Dictionary.capacity]
  change population words.expand.depths n * _ = _
  rw [noOtherLength low ne,Nat.zero_mul]

end Example

end Boundary

end RCompress.Brotli.Singleton
