import RCompress.Formats.Brotli.BookBridge
import RCompress.Cost.ModeRange

namespace RCompress.Brotli.Bridge
open Wire

variable {a : Layout} {plan : Recipe} {c : Code} {xs rest : Bits}

theorem price (ok : a.Valid) (plan : Recipe) :
    (plan.emit (a.count true)).length =
      (plan.emit (a.count false)).length + plan.slots * a.extra := by
  have same := emit_cost plan (a.count true) (a.count false)
  change _ + plan.slots * a.width false = _ + plan.slots * a.width true at same
  rw [(Layout.price ok).1,Nat.mul_add] at same
  omega

theorem change_bound (ok : a.Valid) (u v : Bool)
    (hit : (describe (a.count u) (a.count v)).run xs = some ((c,plan),rest)) :
    (plan.emit (a.count true)).length ≤ (plan.emit (a.count false)).length + 8 := by
  rw [price ok]
  exact Nat.add_le_add_left (Nat.mul_le_mul (exchange hit).2.1 (Layout.price ok).2.2) _

def four : Recipe := .short [63,23,0,1] true
def high : Recipe := .short [0,64] false

theorem attained :
    ((describe 64 140).run (four.emit 64)).isSome = true ∧
    (four.emit 140).length = (four.emit 64).length + 8 := by decide +kernel

/-- The two-symbol large book can read code zero. Even if the entire
    command stream uses only that code, a fixed-book transplant fails. -/
theorem unused :
    ((prefixCode 140).run (high.emit 140)).bind (fun (c,rest) =>
      c.symbol.run (false::rest)) = some (0,[]) ∧
    ((describe 140 64).run (high.emit 140)).isNone = true := by decide +kernel

end RCompress.Brotli.Bridge
