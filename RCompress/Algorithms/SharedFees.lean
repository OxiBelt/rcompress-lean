import RCompress.Algorithms.SharedBins
import RCompress.Formats.Deflate.Shortest

namespace RCompress.Deflate.Cache
open PrefixCode LZ Training RCompress.Deflate.Dynamic

structure Tail where
  ll : Bins
  dd : Bins
  extra : Nat
  fixed : Nat

def capture (ts : List Token) : Tail :=
  ⟨scan 257 286 (left ts),scan 1 30 (right ts),extras ts,Bellman.sum fixedPrice ts⟩

structure Input where
  ll : List Nat
  dd : List Nat
  extra : Nat
  fixed : Nat
  lits : ll.length ≤ 286
  dists : dd.length ≤ 30

def extend (s : Tail) (pre : List Token) : Input :=
  ⟨fill 286 s.ll (pre.map symbol),fill 30 s.dd (right pre),
    extras pre + s.extra,Bellman.sum fixedPrice pre + s.fixed,limit ..,limit ..⟩

def full (ts : List Token) : Input :=
  ⟨histogram (llCount ts) (left ts),histogram (ddCount ts) (right ts),extras ts,
    Bellman.sum fixedPrice ts,by rw [histogram_size];exact (ll_limits ts).2,
    by rw [histogram_size];exact (dd_limits ts).2⟩

theorem equal (pre suffix : List Token) : extend (capture suffix) pre = full (pre++suffix) := by
  have l : left (pre++suffix) = (pre.map symbol) ++ left suffix := by simp [left]
  have d : right (pre++suffix) = right pre ++ right suffix := by simp [right]
  simp only [extend,capture,full,llCount,ddCount,l,d,Cache.exact,extras,Bellman.sum,
    List.map_append,List.sum_append]

def book (s : Input) : Books :=
  ⟨PM.sparse s.ll 15,PM.sparse s.dd 15,
    (PM.sparse_ok (by decide : 0 < 15) (Nat.le_trans (PM.active_bound _)
      (Nat.le_trans s.lits (by decide)))).fits,
    (PM.sparse_ok (by decide : 0 < 15) (Nat.le_trans (PM.active_bound _)
      (Nat.le_trans s.dists (by decide)))).fits⟩

theorem train_eq (ts : List Token) : book (full ts) = train ts := rfl

end RCompress.Deflate.Cache
