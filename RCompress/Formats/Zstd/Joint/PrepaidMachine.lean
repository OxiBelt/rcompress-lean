import RCompress.Formats.Zstd.Joint.SuppliedPrefix
import RCompress.Formats.Zstd.Joint.ContextSolver

namespace RCompress.Zstd.Joined.Stored.Compact.Context
open LZ LZ.Wave LZ.Wave.Joint LZ.Wave.Alphabet Box

def machine (u : Bool) (n : Nat) := {tariff u n with close := complete u}

def repriced (r : Request) := machine (single r.source) r.source.length

theorem unchanged (u : Bool) (n : Nat) (ts : List Token) :
    (machine u n).record ts = (tariff u n).record ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [Machine.record,Machine.record,ih]
    rfl

theorem final_price (u : Bool) {ts : List Token} {h v : Bytes}
    (ok : Expands Group.limits h ts v) :
    (machine u v.length).cost ts = (tariff u v.length).cost ts := by
  have state := (account_for u ok (Nat.le_refl _)).1
  rw [Nat.sub_self] at state
  rw [Machine.cost,Machine.cost,unchanged,state]
  exact congrArg (_ + ·) (at_root u _ rfl)

variable {r : Request} {u : Bool} {i w cap n : Nat} {a : Graph} {x y : Entry}

theorem accurate (small : r.source.length ≤ 131072) : Accurate r (repriced r) := by
  intro ts valid
  rw [repriced,final_price _ valid]
  exact Compact.accurate small _ valid

theorem viable : Viable (machine u n).tariff a w cap i x ↔
    Viable (tariff u n).tariff a w cap i x := by
  simp only [Viable,Admissible,Machine.unique,unchanged]

theorem ready (ok : BitPath.Live a) (legal : Law.SoundRoutes a) (within : i ≤ a.input.size)
    (live : Viable (machine u a.input.size).tariff a w cap i x) : Ready u i x.code :=
  Law.readyRoute ok legal within (viable.mp live)

theorem complete_le {x y : Ledger} (eq : x.state.prior = y.state.prior)
    (low : Lower u x.state.prior x y) :
    x.bits + complete u x.state ≤ y.bits + complete u y.state := by
  have h := low.1
  simp only [Context.terminal,Box.eval,eq] at h
  rw [complete,complete,eq]
  omega

end RCompress.Zstd.Joined.Stored.Compact.Context
