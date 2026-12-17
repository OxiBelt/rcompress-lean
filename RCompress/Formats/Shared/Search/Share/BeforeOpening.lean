import RCompress.Formats.Shared.Search.Share.ThreePlans

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

namespace Pricing

/-- Arbitrary nonnegative setup and per-class costs. The projection
    activation charge is common to one occurrence of this family. -/
structure Tariff where
  setup : Nat
  bill : Job → Path → Nat

namespace Tariff

def closed (t : Tariff) : Selection := fun j =>
  if t.bill j .scan ≤ t.bill j .post then .scan else .post

def localFee (t : Tariff) (j : Job) := min (t.bill j .scan) (t.bill j .post)

def enabled (t : Tariff) : Selection := fun j =>
  if t.bill j .project < t.localFee j then .project else t.closed j

def total (t : Tariff) (js : List Job) (sel : Selection) :=
  fee (fun j => t.bill j (sel j)) js

def cost (t : Tariff) (js : List Job) (sel : Selection) :=
  t.total js sel + if active sel js then t.setup else 0

theorem never (t : Tariff) (j : Job) : t.closed j ≠ .project := by
  rw [closed];split <;> decide

theorem off (t : Tariff) (js : List Job) : ¬active t.closed js :=
  fun h => by obtain ⟨j,_,ok⟩ := uses.mp h;exact t.never j ok

theorem price (t : Tariff) (j : Job) : t.bill j (t.closed j) = t.localFee j := by
  rw [closed,localFee]
  split <;> omega

theorem cheapest (t : Tariff) (j : Job) :
    t.bill j (t.enabled j) = min (t.localFee j) (t.bill j .project) := by
  rw [enabled];split
  · omega
  · rw [price];omega

theorem selects (t : Tariff) (j : Job) :
    t.enabled j = .project ↔ t.bill j .project < t.localFee j := by
  rw [enabled];split
  · simp_all
  next h => exact iff_of_false (t.never j) h

theorem closedBest (t : Tariff) (j : Job) (p : Path) (h : p ≠ .project) :
    t.bill j (t.closed j) ≤ t.bill j p := by
  rw [price,localFee]
  cases p <;> first | omega | contradiction

theorem enabledBest (t : Tariff) (j : Job) (p : Path) :
    t.bill j (t.enabled j) ≤ t.bill j p := by
  rw [cheapest,localFee]
  cases p <;> omega

end Tariff

end Pricing

end RCompress.Shared.Search.Share
