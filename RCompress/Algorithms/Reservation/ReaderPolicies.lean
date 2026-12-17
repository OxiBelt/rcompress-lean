import RCompress.Algorithms.Reservation.StreamForecast

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study

def Charge.Weak (a b : Charge) :=
  a.grew ≤ b.grew ∧ a.slots ≤ b.slots ∧ a.writes ≤ b.writes ∧
  a.held ≤ b.held ∧ a.peak ≤ b.peak

instance (a b : Charge) : Decidable (Charge.Weak a b) := by
  unfold Charge.Weak
  infer_instance

def policies : List Strategy := [.terminal,.minimax,.powers]

theorem member (s : Strategy) : s ∈ policies := by cases s <;> simp [policies]

def front (price : Strategy → Charge) :=
  policies.filter fun a =>
    let own := price a
    !(policies.any fun b => decide ((price b).Weak own ∧ price b ≠ own))

theorem frontier (price : Strategy → Charge) (a : Strategy) :
    a ∈ front price ↔ ∀ b, (price b).Weak (price a) → price b = price a := by
  simp [front,member]

def choose (k : Nat) (xs : List (Event × Charge)) :=
  front fun p => forecast ⟨p,k⟩ xs

theorem correct (a b : Strategy) (k : Nat) (ctx : ContextTables)
    (src : Sources) (ext : Bool) (parts : List Bytes) :
    let price := fun p => aggregate (log ⟨p,k⟩ ctx src ext parts)
    b ∈ choose k (log ⟨a,k⟩ ctx src ext parts) ↔
      ∀ c, (price c).Weak (price b) → price c = price b := by
  simp only [choose,frontier,exactTotal]

theorem independent (a b : Strategy) (k : Nat) (ctx : ContextTables)
    (src : Sources) (ext : Bool) (parts : List Bytes) :
    choose k (log ⟨a,k⟩ ctx src ext parts) = choose k (log ⟨b,k⟩ ctx src ext parts) := by
  simp only [choose,exactTotal]

end Study

end RCompress.Brotli.Growth
