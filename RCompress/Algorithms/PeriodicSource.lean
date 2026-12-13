import RCompress.Spec.SharedPeriod

namespace RCompress.Brotli.Rolling
open LZ

/-- A fixed view for independent reads, including across a
    dictionary boundary. No concatenated source is allocated. -/
structure Snapshot where
  history : Tape
  dict : Buffer
  external : Nat
  localCount : Nat
  deriving Repr, BEq

def Snapshot.period (a : Snapshot) := a.external+a.localCount

def Snapshot.atIndex (a : Snapshot) (i : Nat) :=
  if i < a.external then a.dict[a.dict.size-a.external+i]?.getD 0
  else a.history.back (a.period-i)

def Snapshot.lane (a : Snapshot) (i : Nat) := a.atIndex (i%a.period)

def Snapshot.read (a : Snapshot) (offset count : Nat) :=
  (List.range' offset count).map a.lane

def Snapshot.Valid (a : Snapshot) (h : Bytes) :=
  (∃ w sent, a.history.Staged w sent h) ∧ a.external ≤ a.dict.size ∧
  a.localCount ≤ a.history.available ∧ 0 < a.period

def Snapshot.seed (a : Snapshot) (h : Bytes) := fullView a.dict a.localCount h

namespace Snapshot
variable {a : Snapshot} {h : Bytes}

theorem Valid.enough (ok : a.Valid h) :
    a.localCount ≤ h.length ∧ a.period ≤ (a.seed h).length := by
  obtain ⟨⟨w,s,loaded⟩,fit,room,_⟩ := ok
  have := loaded.available
  simp only [seed,fullView,List.length_append,Array.length_toList,retain_length,period]
  omega

theorem Valid.point (ok : a.Valid h) {i : Nat} (small : i < a.period) :
    a.atIndex i = (a.seed h)[(a.seed h).length-a.period+i]?.getD 0 := by
  have subset := ok.enough.1
  obtain ⟨⟨w,s,loaded⟩,fit,room,_⟩ := ok
  have d := Nat.min_eq_left subset
  simp only [seed,fullView,List.length_append,Array.length_toList,retain_length,d,period,atIndex]
  rw [show a.dict.size+a.localCount-(a.external+a.localCount) = a.dict.size-a.external by omega]
  rw [period] at small
  split
  next past =>
    rw [List.getElem?_append_left (by rw [Array.length_toList];omega),Array.getElem?_toList]
  next current =>
    rw [List.getElem?_append_right (by rw [Array.length_toList];omega),
      Array.length_toList,retain,List.getElem?_drop,loaded.read (by omega)]
    congr 2;omega

theorem Valid.lane (ok : a.Valid h) (i : Nat) :
    a.lane i = LZ.lane (a.seed h) a.period i :=
  ok.point (Nat.mod_lt _ ok.2.2.2)

theorem Valid.scalar (ok : a.Valid h) (n : Nat) :
    a.read 0 n = LZ.scalar (a.seed h) a.period n := by
  rw [read,← List.range_eq_range',← periodic_eq_scalar ok.2.2.2 ok.enough.2]
  exact congrArg (List.map · _) (funext ok.lane)

theorem split (a : Snapshot) (offset l r : Nat) :
    a.read offset (l+r) = a.read offset l ++ a.read (offset+l) r := by
  rw [read,← List.range'_append_1,List.map_append];rfl

end Snapshot
end RCompress.Brotli.Rolling
