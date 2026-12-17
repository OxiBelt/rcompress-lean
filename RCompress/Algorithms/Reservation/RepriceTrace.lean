import RCompress.Algorithms.Reservation.GrowthTrace

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study

/-- Reprice any previous log. The executable projection uses neither
    compressed bytes nor the output, and ignores the original bill. -/
def applyPolicy (q : Settings) (rows : List (Event × Charge)) :=
  rows.map fun row => (row.1,predict q row.1)

theorem replay (a b : Strategy) (k : Nat) (ctx : ContextTables) (src : Sources)
    (ext : Bool) (parts : List Bytes) :
    applyPolicy ⟨b,k⟩ (log ⟨a,k⟩ ctx src ext parts) = log ⟨b,k⟩ ctx src ext parts := by
  rw [exact,exact,applyPolicy,List.map_map]
  rfl

theorem project (q p : Settings) (xs : List (Event × Charge)) :
    applyPolicy q (applyPolicy p xs) = applyPolicy q xs := by
  rw [applyPolicy,applyPolicy,List.map_map];rfl

theorem inputs (a b : Strategy) (k : Nat) (ctx : ContextTables)
    (src : Sources) (ext : Bool) (parts : List Bytes) :
    (log ⟨a,k⟩ ctx src ext parts).map Prod.fst = (log ⟨b,k⟩ ctx src ext parts).map Prod.fst := by
  rw [← replay a b k ctx src ext parts,applyPolicy,List.map_map]
  rfl

theorem all (base : Strategy) (strategies : List Strategy) (k : Nat)
    (ctx : ContextTables) (src : Sources) (ext : Bool) (parts : List Bytes) :
    let xs := log ⟨base,k⟩ ctx src ext parts
    strategies.map (fun policy => applyPolicy ⟨policy,k⟩ xs) =
      strategies.map (fun policy => log ⟨policy,k⟩ ctx src ext parts) := by
  simp only [replay]

end Study

end RCompress.Brotli.Growth
