import RCompress.Formats.Brotli.Snapshots.Order.SmallCounter
import RCompress.Formats.Brotli.Snapshots.Order.CompiledRewards

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Zeta

/-- Changing callbacks beyond the queried cube preserves all tie decisions. -/
theorem localize {α : Type} (fmt : Codec α) {n : Nat} {u v : Reward}
    (eq : ∀ m, m < 2^n → u m = v m) : fmt.optimize n u = fmt.optimize n v := by
  have same (k : Nat) (low : k ≤ 2^n) : fmt.tabulate n u k = fmt.tabulate n v k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Codec.grow,Codec.grow,Codec.atCell,Codec.atCell,ih (by omega),
        Codec.next,Codec.next,eq k low]
  rw [Codec.optimize,Codec.optimize,same _ (Nat.le_refl _)]

theorem lowerOnly {x m n : Nat} (bound : m < 2^n) : fits n x m = contains x m := by
  by_cases yes : contains x m
  · have sub := Nat.and_le_right (n := x) (m := m)
    rw [contains,beq_iff_eq] at yes
    rw [yes] at sub
    exact final (Nat.lt_of_le_of_lt sub bound) bound
  · simp [fits,yes]

namespace Counter
variable {α : Type} (c : Counter α)

/-- Build before the scalar order search. Active keys share a single table. -/
@[noinline] def binder (n : Nat) (a : Array α) : Reward :=
  fun m => if active n m then c.read a m else 0

@[noinline] def prepare (s : Summary) : Array α := c.tabulate s.count s.pages

@[noinline] def optimize (s : Summary) : Cell :=
  let a := c.prepare s
  packed.optimize s.count (c.binder s.count a)

variable {c} {s : Summary} {m : Nat}

theorem answer (safe : c.Exact s.pages.length) (lo : m < 2^s.count) :
    c.binder s.count (c.prepare s) m = s.gain m := by
  have full := sweepLayer c.sequential safe s.count s.count
  rw [prepare,binder,Summary.gain,tabulate,readLayer safe full lo]
  simp only [count,lowerOnly lo]

theorem unchangedOrder (safe : c.Exact s.pages.length) :
    c.optimize s = Pages.apply s :=
  localize packed (fun _ low => answer safe low)

theorem sameResult {n : Nat} {ps : Sample} (safe : c.Exact ps.length)
    (small : n ≤ 16) (size : ps.length < 2^24) :
    c.optimize (summarize n ps) = solution n (reward n ps) := by
  rw [unchangedOrder (by simpa [summarize] using safe :
    c.Exact (summarize n ps).pages.length),refined small size]

end Counter

end Zeta

end Pages

end RCompress.Brotli.Snapshots.OrderDP
