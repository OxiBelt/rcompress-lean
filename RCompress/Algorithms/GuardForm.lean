import RCompress.Algorithms.CheapScan

namespace RCompress.Deflate.Screen.Residual
open LZ

structure Form (s : Meter) : Prop where
  low : 7*s.n ≤ s.sum
  high : s.sum ≤ 10*s.n
  gap : s.sum+1 ≠ 10*s.n
  small : s.phase < 8
  pure : s.sum < 7*s.n+3 → s.sum ≤ 8*s.n ∧ s.phase = 1+(s.sum-7*s.n)

def start : Meter := ⟨0,0,1⟩

def consume (s : Meter) (ts : List Token) := ts.foldl Meter.add s

def delta (ts : List Token) := Bellman.sum fixedPrice ts

theorem joined {s : Meter} (ok : s.phase < 8) (ts : List Token) :
    consume s ts = ⟨s.n+ts.length,s.sum+total false ts,(s.phase+delta ts)%8⟩ := by
  induction ts generalizing s with
  | nil => cases s;simp [consume,total,delta,Bellman.sum,Nat.mod_eq_of_lt ok]
  | cons t ts ih =>
    rw [consume,List.foldl_cons,← consume,ih (s := s.add t) (Nat.mod_lt _ (by decide))]
    simp only [Meter.add,cost_eq,total,List.map_cons,List.sum_cons,delta,Bellman.sum,
      List.length_cons,Meter.mk.injEq];omega

theorem contiguous (s : Meter) (a b : List Token) :
    consume s (a++b) = consume (consume s a) b := List.foldl_append

theorem first : Form start := by
  constructor <;> simp [start]

theorem move {s : Meter} (ok : Form s) (t : Token) : Form (s.add t) := by
  obtain ⟨lo,hi,gap,phase,pure⟩ := ok
  rw [Meter.add,cost_eq]
  cases t with
  | copy d n =>
    have eq : fee false (.copy d n) = 10 := by simp [fee]
    rw [eq]
    constructor <;> dsimp only <;> omega
  | lit b =>
    have h := b.toNat_lt
    have pair : symbolWidth b.toNat = 8 ∨ symbolWidth b.toNat = 9 := by
      unfold symbolWidth;repeat' first | omega | split
    simp only [fee,fixedPrice]
    constructor <;> dsimp only <;> omega

theorem legal {s : Meter} (ok : Form s) (ts : List Token) : Form (consume s ts) := by
  induction ts generalizing s with
  | nil => exact ok
  | cons t ts ih => exact ih (move ok t)

theorem read (ts : List Token) : consume start ts = measure 0 ts := by
  rw [joined first.small]
  simp only [start,measure,Shortest.total,delta,Meter.mk.injEq];omega

def reply (s : Meter) (pos : Nat) := check s.n s.sum (s.phase+pos)

def Matches (s t : Meter) :=
  ∀ (ts : List Token) (pos : Nat), reply (consume s ts) pos = reply (consume t ts) pos

theorem reply_eq (ts : List Token) (pos : Nat) :
    reply (consume start ts) pos = quick pos ts := by
  rw [quick_eq,bounded,simplified,read,reply,measure]
  simp only [check]
  rw [show ((0+fixedBits ts+7)%8+pos)%8 = (pos+fixedBits ts+7)%8 by omega]

theorem shift {s t : Meter} (eq : Matches s t) (ts : List Token) :
    Matches (consume s ts) (consume t ts) := by
  intro a pos
  rw [← contiguous,← contiguous]
  exact eq (ts++a) pos

end RCompress.Deflate.Screen.Residual
