import RCompress.Cost.CycleGate
import RCompress.Pipeline.Refresh

namespace RCompress.Brotli.Rolling
open LZ

/-- A packet boundary can use replacement when the output is still
    resident, or regenerate only its final window when it has left. -/
def rotate (s : Ring) (w d n : Nat) :=
  s.cells.size == w && Rotate.profitable w d n

def guarded (s : Ring) (dict : Buffer) (w d n : Nat) :=
  if rotate s w d n then Rotate.finish s dict d n
  else s.bulk w ((freeze s dict d).pull (n-w) (min n w))

def immediate (s : Ring) (dict : Buffer) (w d : Nat) (xs : Buffer) :=
  if rotate s w d xs.size then Rotate.finish s dict d xs.size
  else s.bulk w xs

def stores (s : Ring) (w d n : Nat) :=
  if rotate s w d n then (Rotate.plan w d n).writes else min n w

variable {s : Ring} {dict xs : Buffer} {h : Bytes} {w d n : Nat}

theorem fits (s : Ring) (w d n : Nat) (enabled : rotate s w d n) :
    s.cells.size = w ∧ Rotate.profitable w d n := by simpa [rotate] using enabled

theorem optimalCount (s : Ring) (room : 0 < w) (pos : 0 < d) (n : Nat) :
    stores s w d n = traffic s.cells.size w d n := by
  rw [stores,traffic]
  split
  next yes =>
    rw [ite_eq_left (fits _ _ _ _ yes).1]
    exact (Rotate.optimal room pos n).2.2.1
  next no =>
    split
    next same =>
      have eq : Rotate.profitable w d n = false := by simpa [rotate,same] using no
      rw [Rotate.tie room pos eq,Nat.min_comm]
    next => rfl

theorem guarded_ok (old : s.Growing w h) (room : 0 < w) (pos : 0 < d)
    (fit : d ≤ min w h.length + dict.size) (n : Nat) :
    (guarded s dict w d n).Growing w (h++(freeze s dict d).read 0 n) := by
  rw [guarded]
  split
  next enabled =>
    have ok := refreshed old room pos fit n
    rwa [refresh,ite_eq_left (fits _ _ _ _ enabled).1] at ok
  next => exact drained old _ _

theorem immediate_ok (old : s.Growing w h) (room : 0 < w) (pos : 0 < d)
    (fit : d ≤ min w h.length + dict.size) (same : xs.toList = (freeze s dict d).read 0 n) :
    (immediate s dict w d xs).Growing w (h++xs.toList) := by
  rw [immediate]
  split
  next yes =>
    have count := congrArg List.length same
    simp [Snapshot.read] at count
    rw [count,same]
    rw [count] at yes
    have ok := guarded_ok old room pos fit n
    rwa [guarded,ite_eq_left yes] at ok
  next => exact old.bulk _

end RCompress.Brotli.Rolling
