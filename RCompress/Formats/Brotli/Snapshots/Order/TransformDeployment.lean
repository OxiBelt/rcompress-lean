import RCompress.Formats.Brotli.Snapshots.Order.SetupMode

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Zeta

/-- Materialized rewards for a batch of optimizations on the same pages. -/
inductive Access
  | scan (s : Summary)
  | small (n : Nat) (a : Array UInt8)
  | large (n : Nat) (a : Array UInt16)

namespace Access

def extra : Access → Nat
  | .scan _ => 0
  | .small _ a => a.size
  | .large _ a => 2*a.size

def query : Access → Reward
  | .scan s => s.gain
  | .small n a => byte.binder n a
  | .large n a => word.binder n a

@[noinline] def make (s : Summary) : Mode → Access
  | .linear => .scan s
  | .u8 => .small s.count (byte.prepare s)
  | .u16 => .large s.count (word.prepare s)

@[noinline] def batch (r : Rates) (t cap : Nat) (s : Summary) :=
  make s (Mode.pick r s.count t s.pages.length cap)

variable {s : Summary} {m : Mode}

theorem grant (ok : Mode.legal s.pages.length m) :
    (make s m).extra = Mode.bytes s.count m := by
  cases m with
  | linear => rfl
  | u8 => exact Counter.cells ((byteSafe _).mpr ok) _
  | u16 => exact congrArg (fun z => 2*z) (Counter.cells ((wordSafe _).mpr ok) _)

theorem localEq (ok : Mode.legal s.pages.length m) {i : Nat} (h : i < 2^s.count) :
    (make s m).query i = s.gain i := by
  cases m with
  | linear => rfl
  | u8 => exact Counter.answer ((byteSafe _).mpr ok) h
  | u16 => exact Counter.answer ((wordSafe _).mpr ok) h

theorem bounded (r : Rates) (t cap : Nat) (s : Summary) :
    (batch r t cap s).extra ≤ cap := by
  have h := (Mode.minimum r s.count t s.pages.length cap).1
  rw [batch,grant h.1];exact h.2

theorem same (r : Rates) (t cap : Nat) (s : Summary) (extraFee : Reward) :
    packed.optimize s.count (fun i => (batch r t cap s).query i + extraFee i) =
    packed.optimize s.count (fun i => s.gain i + extraFee i) := by
  apply localize packed
  intro i h
  rw [batch,localEq (Mode.minimum r s.count t s.pages.length cap).1.1 h]

end Access

def adaptive (r : Rates) (cap n : Nat) (ps : Sample) : Option Cell :=
  if n ≤ 16 ∧ ps.length < 2^24 then
    let s := summarize n ps
    some (Mode.run s (Mode.pick r n 1 s.pages.length cap))
  else none

theorem replacement (r : Rates) (cap n : Nat) (ps : Sample) :
    adaptive r cap n ps = synthesize n ps := by
  rw [adaptive,synthesize]
  split
  · exact congrArg some (Mode.safe (summarize n ps) r cap)
  · rfl

end Zeta

end Pages

end RCompress.Brotli.Snapshots.OrderDP
