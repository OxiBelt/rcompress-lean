import RCompress.Formats.Brotli.Snapshots.StableLabels

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

namespace Online

structure Buffer where
  table : Array UInt64 := #[]
  stream : Array Nat := #[]
  comparisons : Nat := 0
  deriving Repr, BEq, DecidableEq

def bufferOK (k : Nat) (vs : List UInt64) (s : Buffer) :=
  Represents s.table.toList vs ∧ s.table.size ≤ k ∧
    s.stream.toList = ranks s.table.toList vs ∧ s.comparisons ≤ vs.length*k

theorem empty (k : Nat) : bufferOK k [] {} := by simp [bufferOK,Represents,ranks]

/-- The first missing ordinal is already the insertion index. -/
def add (k : Nat) (s : Buffer) (x : UInt64) : Option Buffer :=
  let i := s.table.idxOf x
  let cost := s.comparisons + min (i+1) s.table.size
  if i < s.table.size then some ⟨s.table,s.stream.push i,cost⟩
  else if s.table.size < k then some ⟨s.table.push x,s.stream.push i,cost⟩
  else none

theorem remains {book vs : List UInt64} (ok : Represents book vs)
    {x : UInt64} (mem : x ∈ book) : Represents book (vs++[x]) := by
  refine ⟨ok.1,?_⟩
  intro y
  rw [List.mem_append,List.mem_singleton,←ok.2]
  grind

theorem step {k : Nat} {s next : Buffer} {vs : List UInt64} {x : UInt64}
    (ok : bufferOK k vs s) (hit : add k s x = some next) :
    bufferOK k (vs++[x]) next := by
  obtain ⟨table,cap,stream,spent⟩ := ok
  have work : s.comparisons + min (s.table.idxOf x + 1) s.table.size ≤ (vs++[x]).length*k := by
    rw [List.length_append,List.length_singleton,Nat.succ_mul]
    omega
  dsimp only [add] at hit
  split at hit
  next yes =>
    cases hit
    have mem := Array.idxOf_lt_size_iff.mp yes
    refine ⟨remains table (by simpa using mem),cap,?_,work⟩
    simp [stream,ranks,ordinal]
  next no =>
    split at hit
    next room =>
      cases hit
      have absent : x ∉ s.table.toList := by
        intro h
        exact no (Array.idxOf_lt_size_iff.mpr (by simpa using h))
      refine ⟨by rw [Array.toList_push];exact extended table absent,
        by rw [Array.size_push];exact room,?_,work⟩
      have stable := fixed table [x]
      simp only [Array.toList_push,stream,ordinal,missing absent]
      unfold ranks
      rw [List.map_append,List.map_singleton,fresh absent]
      exact congrArg (· ++ [s.table.toList.length]) stable.symm
    next => contradiction

end Online

end Palette

end RCompress.Brotli.Snapshots
