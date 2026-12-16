import RCompress.Formats.Brotli.Reference.UniqueLastWord

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Example

theorem need (s : Standard) (large : Bool) : Required s large (data true) 4 finalID wanted := by
  apply firstBeyond (distant s true large)
  intro j hit
  exact Nat.le_of_eq (uniqueHit hit).2.symm

theorem shortestRequired (s : Standard) (large : Bool) :
    Required s large (data true) 4 finalID wanted ∧
    (data true).put.length = exclusiveSize ∧
    ∀ f n id out raw, Required s large f n id out → Shared.File.WireWord large f raw →
      (data true).put.length ≤ raw.length := by
  have size : (data true).put.length = exclusiveSize := exactFile true
  exact ⟨need ..,size,fun _ _ _ _ _ h word => Nat.le_trans (Nat.le_of_eq size)
    (minimumRequired h word)⟩

theorem noOrdinary {s : Standard} {large : Bool} {n id : Nat} {c : Choice}
    (hit : SourceHit s large (data true) n id wanted)
    (ok : c.Valid (address (data true) id)) : c.window.large = true := by
  obtain ⟨rfl,rfl⟩ := uniqueHit hit
  exact forced (need _ _) _ hit _ ok

theorem streamFloor {s : Standard} {large : Bool} {n id : Nat} {word : Bytes}
    (competes : Spelling s large (data true) n id wanted word) : 14 ≤ word.length := by
  obtain ⟨rfl,rfl⟩ := uniqueHit competes.1
  have result := (optimalAt competes.1 competes.2.1).2 _ (Nat.le_refl _) _ competes
  have len : (encode (data true) 4 finalID wanted.length).length = 14 := byteCount s true
  rw [len] at result
  exact result

end Example

end Boundary

end RCompress.Brotli.Singleton
