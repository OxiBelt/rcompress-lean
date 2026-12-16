import RCompress.Formats.Brotli.Reference.EarliestAttained

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Example

def late (cut : Bool) : Bytes :=
  [17,74,if cut then 8 else 12,0,64,128,0,8,65,2,155,6,0,0]

def early : Bytes := [98,0,0,59,4,64,8,18,128,3,32,0]

theorem lateWire (cut : Bool) :
    encode (data cut) 4 finalID (outcome cut).length = late cut := by
  rw [encode,firstWide]
  cases cut <;> decide +kernel

theorem earlyWire : encode (data false) 4 32767 special.length = early := by
  rw [encode,address,lz]
  decide +kernel

theorem exactLate (s : Standard) (cut large : Bool) (k : Nat) :
    Shared.decompress s large (data cut).put k (late cut) =
      if (outcome cut).length ≤ k then some (outcome cut) else none := by
  rw [← lateWire]
  exact exactBudget (distant s cut large).toSourceHit (wire cut large) (by cases cut <;> decide)

theorem exactEarly (s : Standard) (large : Bool) (k : Nat) :
    Shared.decompress s large (data false).put k early =
      if special.length ≤ k then some special else none := by
  rw [← earlyWire]
  exact exactBudget (earlier s large) (wire false large) (by decide)

end Example

end Boundary

end RCompress.Brotli.Singleton
