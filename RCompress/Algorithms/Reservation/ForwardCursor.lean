import RCompress.Algorithms.Reservation.ExtendTable

namespace RCompress.LZ.Reservation

namespace Plan

structure State where
  rows : Table
  cursor : Nat
  probes : Nat
  deriving Repr

def root : State := ⟨seed,0,0⟩

structure Good (p : Budget) (s : State) : Prop where
  valid : Correct p s.rows
  inside : s.cursor < s.rows.size
  discarded : Skipped p s.rows.size 0 s.cursor
  accounting : s.probes+1 = s.rows.size+s.cursor

def scan (p : Budget) (s : State) :=
  seek p s.rows s.cursor s.probes (s.rows.size-s.cursor)

def record (s : State) (a : Answer) : State :=
  ⟨append s.rows a,a.index,a.probes⟩

variable {p : Budget} {s : State} {a : Answer}

theorem rootGood (p : Budget) : Good p root :=
  ⟨initial p,Nat.zero_lt_one,Skipped.refl p 1 0,rfl⟩

theorem inspected (ok : Good p s) :
    Search p s.rows s.cursor s.probes (scan p s) :=
  search ok.valid (Nat.add_sub_of_le (Nat.le_of_lt ok.inside))

theorem advance (ok : Good p s) (ans : Search p s.rows s.cursor s.probes a)
    (hit : a.index < s.rows.size) : Good p (record s a) := by
  refine ⟨extend ok.valid ok.discarded ans hit,?_,?_,?_⟩
  · dsimp only [record]
    rw [newer]
    omega
  · dsimp only [record]
    rw [newer]
    exact (ok.discarded.trans ans.skipped).later (Nat.le_of_lt hit) (Nat.le_succ _)
  · dsimp only [record]
    rw [newer,ans.charge,ite_eq_left hit]
    have := ans.first
    have := ok.accounting
    omega

end Plan

end RCompress.LZ.Reservation
