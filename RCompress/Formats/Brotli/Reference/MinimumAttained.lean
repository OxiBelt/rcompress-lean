import RCompress.Formats.Brotli.Reference.LastAddress

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Example

theorem legalMessage (s : Standard) (cut large : Bool) :
    Shared.decompress s large (data cut).put (outcome cut).length
      (encode (data cut) 4 finalID (outcome cut).length) = some (outcome cut) :=
  roundtrip (distant s cut large).toSourceHit (by cases cut <;> decide) (Nat.le_refl _)

theorem shortestFile (s : Standard) (large : Bool) :
    Beyond s large (data false) 4 finalID special ∧
    (data false).put.length = firstSize ∧
    ∀ f n id out raw, Beyond s large f n id out → Shared.File.WireWord large f raw →
      (data false).put.length ≤ raw.length := by
  have sz : (data false).put.length = firstSize := exactFile false
  exact ⟨distant ..,sz,fun _ _ _ _ _ h word => Nat.le_trans (Nat.le_of_eq sz) (fileMinimum h word)⟩

theorem earlier (s : Standard) (large : Bool) : SourceHit s large (data false) 4 32767 special := by
  have pair : (dict false).get 4 32767 = some special := by
    rw [exactLookup false (by decide)]
    rfl
  have alt : Static 4 (repeated false 63) 32767 special :=
    Static.first (ds := repeated false 62) (Dictionary.get_iff.mp pair)
  exact ⟨fileValid ..,by decide,by decide,_,start false s,alt⟩

theorem earlierPrice (s : Standard) :
    address (data false) 32767 = 2130009 ∧
    (encode (data false) 4 32767 4).length = 12 ∧
    (choose (address (data false) 32767)).window.large = false := by
  have e : address (data false) 32767 = 2130009 := by rw [address,lz]
  have w : (encode (data false) 4 32767 4).length = bytePrice 4 2130009 :=
    (lengthsExact (earlier s false)).trans (congrArg (bytePrice 4) e)
  rw [e,w]
  decide +kernel

end Example

end Boundary

end RCompress.Brotli.Singleton
