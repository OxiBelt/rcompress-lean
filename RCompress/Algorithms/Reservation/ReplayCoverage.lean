import RCompress.Algorithms.Reservation.TokenReport

namespace RCompress.LZ.Reservation.Compact
namespace Deflate
open RCompress.Deflate RCompress.Deflate.Dynamic Scheduled

namespace Survey

structure Totals where
  growth : Nat := 0
  slots : Nat := 0
  before : Nat := 0
  after : Nat := 0
  saved : Nat := 0
  reduced : Nat := 0
  delivered : Nat := 0
  peak : Nat := 0
  staging : Nat := 0
  deriving DecidableEq, Repr

def add (t : Totals) (r : Row) : Totals :=
  let growing := r.before < r.after
  ⟨t.growth + (if growing then 1 else 0),t.slots + (if growing then r.after else 0),
    t.before+r.full,t.after+r.compact,t.saved+(r.full-r.compact),
    t.reduced + (if r.compact < r.full then 1 else 0),
    t.delivered+r.output,max t.peak r.peak,max t.staging r.output⟩

def sum (rows : List Row) : Totals := rows.foldl add {}

theorem balance (rows : List Row) (t : Totals)
    (ok : t.after + t.saved = t.before) :
    let cost := rows.foldl add t
    cost.after + cost.saved = cost.before := by
  induction rows generalizing t with
  | nil => exact ok
  | cons r rs ih =>
    rw [List.foldl_cons]
    apply ih
    have le : r.compact ≤ r.full := Nat.min_le_left ..
    dsimp only [add]
    omega

theorem charged {s : Strategy} {batch k : Nat} {ts : List Token}
    {xs : Bytes} {log : List Row} (ok : report s batch k ts = some (xs,log))
    (next : Strategy) (width : Nat) :
    let alternative := price next width ts
    report next width k ts = some (xs,alternative) ∧
    (sum alternative).before = (sum alternative).after + (sum alternative).saved ∧
    alternative.length = (group width ts).length-1 := by
  intro alternative
  exact ⟨substitute ok next width,(balance alternative {} rfl).symm,count ..⟩

end Survey

end Deflate

end RCompress.LZ.Reservation.Compact
