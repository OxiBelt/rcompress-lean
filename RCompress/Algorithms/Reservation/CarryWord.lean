import RCompress.Algorithms.Reservation.WordIntervals

namespace RCompress.LZ.Reservation

namespace Marks

namespace Wide

/-- Word shared by consecutive reverse intervals, plus explicit
    request counters. At aligned boundaries no word is live. -/
structure Latch where
  hot : UInt64
  loads : Nat
  counts : Nat
  deriving Repr, DecidableEq

def Holds (b : Words) (high : Nat) (l : Latch) :=
  high%64 ≠ 0 → l.hot = word b (high/64)

def begin (b : Words) (high : Nat) : Latch :=
  if high%64 = 0 then ⟨0,0,0⟩ else ⟨word b (high/64),1,0⟩

def fetch (b : Words) (high : Nat) (l : Latch) : Latch :=
  if high%64 = 0 then ⟨word b ((high-1)/64),l.loads+1,l.counts+1⟩
  else ⟨l.hot,l.loads,l.counts+1⟩

theorem initial (b : Words) (high : Nat) :
    Holds b high (begin b high) ∧ (begin b high).loads+high/64 = (high+63)/64 ∧
      (begin b high).counts = 0 := by
  unfold Holds begin
  split <;> simp only <;> grind

variable {b : Words} {high n : Nat} {l : Latch}

theorem current (ok : Holds b high l) :
    (fetch b high l).hot = word b ((high-1)/64) := by
  rw [fetch]
  split
  · rfl
  next no =>
    dsimp only
    rw [ok no,show (high-1)/64 = high/64 by omega]

theorem retain (ok : Holds b high l) (live : 0 < n) (inside : n ≤ high) :
    Holds b (high-width high n) (fetch b high l) := by
  intro _
  rw [current ok,(fitsChunk live inside).2.2.2.1]

end Wide

end Marks

end RCompress.LZ.Reservation
