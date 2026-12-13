import RCompress.Algorithms.ZeroCache

namespace RCompress.Deflate.Describe.Zeros
open RCompress.Deflate.Dynamic

/-- Remaining lengths after exactly k long commands. -/
def range (n k : Nat) :=
  List.range' (n-138*k) ((n-11*k)+1-(n-138*k))

def read (p : Prices) (t : Table) (k m : Nat) :=
  if k = 0 then head p t m else Table.get t m

def viable (p : Prices) (t : Table) (n k : Nat) :=
  (range n k).filterMap fun m => read p t k m

/-- With zero remainder available no positive-cost command is needed. -/
def cheapest (p : Prices) (t : Table) (n k : Nat) : Option Nat :=
  if n < 11*k then none
  else if n ≤ 138*k then some 0
  else ((viable p t n k).minOn? Quote.price).map Quote.price

def Price (p : Prices) (n k fee : Nat) :=
  ∃ m rs, m + 11*k ≤ n ∧ n ≤ m + 138*k ∧
    Plan p (prior none k) (List.replicate m 0) rs ∧ fee = cost p rs

structure Minimum (P : Nat → Prop) (v : Option Nat) : Prop where
  sound : ∀ x, v = some x → P x
  cover : ∀ y, P y → ∃ x, v = some x ∧ x ≤ y

variable {p : Prices} {t : Table} {k n m largest : Nat}

theorem range_iff (fits : 11*k ≤ n) :
    m ∈ range n k ↔ m+11*k ≤ n ∧ n ≤ m+138*k := by
  rw [range,List.mem_range']
  constructor
  · rintro ⟨j,le,eq⟩;omega
  · intro bounds;exact ⟨m-(n-138*k),by omega,by omega⟩

theorem read_ok (disabled : p 18 = 0) (ok : Table.Valid t p 0 largest) (le : m ≤ largest) :
    Best p (prior none k) (List.replicate m 0) (read p t k m) := by
  unfold read prior
  split
  · exact head_ok disabled ok le
  · exact ok.2 _ le

theorem exact (disabled : p 18 = 0) (ok : Table.Valid t p 0 largest)
    (size : n ≤ largest) (k : Nat) : Minimum (Price p n k) (cheapest p t n k) := by
  rw [cheapest]
  split
  next over =>
    refine ⟨by simp,?_⟩
    rintro _ ⟨m,_,low,_⟩
    omega
  next can =>
    have enough := Nat.le_of_not_gt can
    split
    next alone =>
      constructor
      · intro x h;cases h
        exact ⟨0,[],by omega,by omega,.empty _,rfl⟩
      · exact fun y _ => ⟨0,rfl,Nat.zero_le y⟩
    next =>
      constructor
      · intro x h
        obtain ⟨q,hit,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨m,mem,get⟩ := List.mem_filterMap.mp (List.minOn?_mem hit)
        obtain ⟨lo,hi⟩ := (range_iff enough).mp mem
        obtain ⟨valid,fee⟩ := (read_ok disabled ok (by omega : m ≤ largest)).sound _ get
        exact ⟨m,_,lo,hi,valid,fee⟩
      · rintro y ⟨m,rs,lo,hi,plan,rfl⟩
        obtain ⟨q,hit,le⟩ := (read_ok (k := k) disabled ok (by omega : m ≤ largest)).cover _ plan
        have mem : q ∈ viable p t n k :=
          List.mem_filterMap.mpr ⟨m,(range_iff enough).mpr ⟨lo,hi⟩,hit⟩
        exact ⟨_,Option.map_eq_some_iff.mpr
          ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem),rfl⟩,
          Nat.le_trans (List.apply_minOn_le_of_mem mem) le⟩

end RCompress.Deflate.Describe.Zeros
