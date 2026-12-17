import RCompress.Algorithms.Reservation.PrefixAllowance

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study

variable {q p : Settings} {ctx : ContextTables} {src : Sources} {ext : Bool}
    {parts : List Bytes} {out : Bytes}

theorem fresh (k : Nat) (ctx : ContextTables) (src : Sources) (ext : Bool) :
    (Resume.start ctx src ext).feed k [] = Resume.start ctx src ext := by
  rw [Resume.Cursor.feed,Resume.pump_none (by rfl)];rfl

theorem resize (ok : Growth.decode q ctx src ext parts = some out)
    (fit : out.length ≤ p.limit) :
    applyPolicy p (log q ctx src ext parts) = log p ctx src ext parts := by
  rw [decodeEq,← same q ctx src ext parts] at ok
  have trace := adjust (r := Resume.start ctx src ext) (k := q.limit) parts (Nat.zero_le _) ok fit
  rw [exact,exact,fresh,fresh,trace,applyPolicy,List.map_map]
  rfl

theorem priceAt (ok : Growth.decode q ctx src ext parts = some out)
    (fit : out.length ≤ p.limit) :
    forecast p (log q ctx src ext parts) = aggregate (log p ctx src ext parts) := by
  rw [summed,resize ok fit]

theorem compareAt (ok : Growth.decode q ctx src ext parts = some out)
    {k : Nat} (fit : out.length ≤ k) (b : Strategy) :
    let price := fun a => aggregate (log ⟨a,k⟩ ctx src ext parts)
    b ∈ choose k (log q ctx src ext parts) ↔
      ∀ c, (price c).Weak (price b) → price c = price b := by
  have agree (a : Strategy) : forecast ⟨a,k⟩ (log q ctx src ext parts) =
      aggregate (log ⟨a,k⟩ ctx src ext parts) := priceAt ok fit
  simp only [choose,frontier,agree]

end Study

end RCompress.Brotli.Growth
