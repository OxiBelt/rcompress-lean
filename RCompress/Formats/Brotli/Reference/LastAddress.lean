import RCompress.Formats.Brotli.Reference.CompiledSlots

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Example

def repeated (cut : Bool) (k : Nat) := List.replicate k (dict false) ++ [dict cut]
def outcome (cut : Bool) := if cut then wanted else special

theorem start (cut : Bool) (s : Standard) :
    ((data cut).compile s).order 0 = some (repeated cut 63) := by
  change some ((tables cut).dictionaries s) = _
  rw [order];rfl

theorem final (cut : Bool) (k : Nat) :
    Static 4 (repeated cut k) ((k+1)*fullCapacity-1) (outcome cut) := by
  induction k with
  | zero => exact .first (Dictionary.get_iff.mp (terminal cut))
  | succ k ih =>
    have step : repeated cut (k+1) = dict false :: repeated cut k := by
      rw [repeated,List.replicate_succ,List.cons_append];rfl
    rw [step]
    apply Static.later
    · rw [slots];unfold fullCapacity;omega
    · rw [slots,show (k+1+1)*fullCapacity-1-fullCapacity =
        (k+1)*fullCapacity-1 by unfold fullCapacity;omega]
      exact ih

theorem distant (s : Standard) (cut large : Bool) :
    Beyond s large (data cut) 4 finalID (outcome cut) := by
  have hit : Static 4 (repeated cut 63) finalID (outcome cut) := final cut 63
  exact ⟨⟨fileValid cut large,by decide,by decide,_,start cut s,hit⟩,
    by rw [firstWide];exact Nat.lt_succ_self _⟩

theorem extended (cut : Bool) :
    choose (address (data cut) finalID) =
      ⟨extendedWindow,wide,numeric (params true wide) (ordinaryMax+1)⟩ := by
  rw [firstWide,choose,ite_eq_right (by omega)]

theorem byteCount (s : Standard) (cut : Bool) :
    (encode (data cut) 4 finalID (outcome cut).length).length = 14 := by
  rw [lengthsExact (distant s cut false).toSourceHit,firstWide]
  decide +kernel

end Example

end Boundary

end RCompress.Brotli.Singleton
