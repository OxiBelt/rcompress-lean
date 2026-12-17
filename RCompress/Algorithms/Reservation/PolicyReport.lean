import RCompress.Algorithms.Reservation.GrowthReport

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study

variable {q p : Settings} {ctx : ContextTables} {src : Sources} {ext : Bool}
    {parts : List Bytes} {out : LZ.Buffer}

theorem meterEq (ok : (meter q ctx src ext parts).output = some out) :
    Growth.decode q ctx src ext parts = some out.toList := by
  rw [← (instrument ..).1,ok];rfl

theorem projectMeter (ok : (meter q ctx src ext parts).output = some out)
    (fit : out.size ≤ p.limit) :
    applyPolicy p (meter q ctx src ext parts).rows =
      (meter p ctx src ext parts).rows := by
  rw [(instrument q ..).2,(instrument p ..).2]
  exact resize (meterEq ok) (by rwa [Array.length_toList])

theorem allCharges (ok : (meter q ctx src ext parts).output = some out)
    (fit : out.size ≤ p.limit) :
    forecast p (meter q ctx src ext parts).rows =
      aggregate (meter p ctx src ext parts).rows := by
  rw [summed,projectMeter ok fit]

theorem selected (ok : (meter q ctx src ext parts).output = some out)
    {k : Nat} (fit : out.size ≤ k) (b : Strategy) :
    let price := fun a => aggregate (meter ⟨a,k⟩ ctx src ext parts).rows
    b ∈ choose k (meter q ctx src ext parts).rows ↔
      ∀ c, (price c).Weak (price b) → price c = price b := by
  have allPrices (p : Strategy) :
      forecast ⟨p,k⟩ (meter q ctx src ext parts).rows =
        aggregate (meter ⟨p,k⟩ ctx src ext parts).rows := allCharges ok fit
  simp only [choose,frontier,allPrices]

end Study

end RCompress.Brotli.Growth
