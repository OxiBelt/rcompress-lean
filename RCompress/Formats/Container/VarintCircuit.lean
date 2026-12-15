import RCompress.Formats.Container.VarintTree

namespace RCompress.Wire

/-- A leaf can transform one byte arbitrarily. A binary node
    may compute any function on its two incoming messages. -/
inductive LaneCircuit (α : Type) where
  | fixed (a : α)
  | lane (i : Nat) (read : UInt8 → α)
  | node (f : α → α → α) (l r : LaneCircuit α)

namespace LaneCircuit

abbrev Input := Nat → UInt8

variable {α : Type}

def run (xs : Input) : LaneCircuit α → α
  | .fixed a => a
  | .lane i read => read (xs i)
  | .node f l r => f (l.run xs) (r.run xs)

def probes : LaneCircuit α → List Nat
  | .fixed _ => []
  | .lane i _ => [i]
  | .node _ l r => l.probes ++ r.probes

def depth : LaneCircuit α → Nat
  | .fixed _ | .lane .. => 0
  | .node _ l r => max l.depth r.depth + 1

def joins : LaneCircuit α → Nat
  | .fixed _ | .lane .. => 0
  | .node _ l r => l.joins + r.joins + 1

def Sensitive (p : Input → Bool) (i : Nat) :=
  ∃ a b : Input, (∀ j, j ≠ i → a j = b j) ∧ p a ≠ p b

end LaneCircuit
end RCompress.Wire

namespace RCompress.Wire.LaneCircuit

variable {α : Type} {x y : Input} {n : Nat}

theorem local_eq (c : LaneCircuit α) (agree : ∀ i ∈ c.probes, x i = y i) : c.run x = c.run y := by
  induction c with
  | fixed => rfl
  | lane i read => rw [run,run,agree i (by simp [probes])]
  | node f l r il ir =>
    rw [run,run,il (fun i h => agree i (List.mem_append_left _ h)),
      ir (fun i h => agree i (List.mem_append_right _ h))]

theorem limits (c : LaneCircuit α) :
    c.probes.length ≤ 2^c.depth ∧ c.probes.length ≤ c.joins + 1 := by
  induction c with
  | fixed => simp [probes,joins]
  | lane => simp [probes,joins,depth]
  | node f l r hl hr =>
    rw [probes,List.length_append,depth,Nat.pow_succ,joins]
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left l.depth r.depth)
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right l.depth r.depth)
    omega

theorem necessity (p : Input → Bool) (influence : ∀ i, i < n → Sensitive p i)
    (c : LaneCircuit α) (out : α → Bool) (law : ∀ a, out (c.run a) = p a) :
    n ≤ c.probes.length ∧ n ≤ 2^c.depth ∧ n ≤ c.joins + 1 := by
  have all : List.range n ⊆ c.probes := by
    intro i mem
    obtain ⟨a,b,same,neq⟩ := influence i (List.mem_range.mp mem)
    apply Classical.byContradiction
    intro absent
    exact neq (by
      rw [← law,← law,c.local_eq (x := a) (y := b)
        (fun j h => same j (by rintro rfl;contradiction))])
  have ln : n ≤ c.probes.length := by
    simpa using (List.nodup_range.length_le_of_subset all)
  exact ⟨ln,Nat.le_trans ln c.limits.1,Nat.le_trans ln c.limits.2⟩

end RCompress.Wire.LaneCircuit

namespace RCompress.Wire.Varint.Stream.Network
open LaneCircuit

def segment (xs : Input) (i n : Nat) : Bytes := (List.range' i n).map xs

/-- Prune every all-identity subtree, including its incoming join. -/
def plan : Nat → Nat → Nat → LaneCircuit Tile
  | 0, i, n => if n = 0 then .fixed Tile.zero else .lane i Tile.single
  | h+1, i, n =>
    if n ≤ 2^h then plan h i n
    else .node Tile.join (plan h i (2^h)) (plan h (i+2^h) (n-2^h))

def flag (n : Nat) (xs : Input) : Bool :=
  (segment xs 0 n).any (fun b => b.toNat < 128)

end RCompress.Wire.Varint.Stream.Network

namespace RCompress.Wire.Varint.Stream.Network
open LaneCircuit

variable {n h : Nat}

theorem split (i j n : Nat) (le : j ≤ n) :
    List.range' i j ++ List.range' (i+j) (n-j) = List.range' i n := by
  simp [Nat.add_sub_of_le le]

theorem row (h i n : Nat) (room : n ≤ 2^h) (xs : Input) :
    (plan h i n).run xs = Tile.fold (segment xs i n) ∧
    (plan h i n).probes = List.range' i n ∧
    (plan h i n).depth ≤ h ∧ (plan h i n).joins = n-1 := by
  induction h generalizing i n with
  | zero =>
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl|rfl <;> simp [plan,run,probes,depth,joins,segment,Tile.fold]
  | succ h ih =>
    rw [plan]
    split
    next small =>
      obtain ⟨law,seen,level,work⟩ := ih i n small
      exact ⟨law,seen,by omega,work⟩
    next large =>
      rw [Nat.pow_succ] at room
      have pos := Nat.two_pow_pos h
      obtain ⟨a,p,d,w⟩ := ih i (2^h) (Nat.le_refl _)
      obtain ⟨b,q,e,v⟩ := ih (i+2^h) (n-2^h) (by omega)
      have eq := split i (2^h) n (by omega)
      rw [run,a,b,← Tile.concat,probes,p,q,eq,depth,joins,w,v]
      unfold segment
      rw [← List.map_append,eq]
      exact ⟨rfl,rfl,by omega,by omega⟩

theorem closed (bs : Bytes) :
    (Tile.fold bs).closed = bs.any (fun b => b.toNat < 128) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases stop : b.toNat < 128 <;> simp [Tile.fold,Tile.join,Tile.single,stop,ih]

theorem upper (room : n ≤ 2^h) (xs : Input) :
    ((plan h 0 n).run xs).closed = flag n xs := by
  rw [(row h 0 n room xs).1,closed];rfl

end RCompress.Wire.Varint.Stream.Network

namespace RCompress.Wire.Varint.Stream.Network
open LaneCircuit

variable {i n h : Nat} {α : Type}

def missed (_ : Nat) : UInt8 := 128
def stopAt (i j : Nat) : UInt8 := if i = j then 0 else 128

theorem sensitive (i : Nat) (lt : i < n) : Sensitive (flag n) i := by
  refine ⟨missed,stopAt i,fun j ne => ?_,?_⟩
  · simp [missed,stopAt,Ne.symm ne]
  · have a : flag n missed = false := by
      simp [flag,segment,missed]
    have b : flag n (stopAt i) = true := by
      refine List.any_eq_true.mpr ⟨stopAt i i,List.mem_map_of_mem ?_,by simp [stopAt]⟩
      rw [← List.range_eq_range']
      exact List.mem_range.mpr lt
    rw [a,b];decide

theorem lower (c : LaneCircuit α) (out : α → Bool)
    (law : ∀ xs, out (c.run xs) = flag n xs) :
    n ≤ c.probes.length ∧ n ≤ 2^c.depth ∧ n ≤ c.joins+1 :=
  necessity _ sensitive c out law

/-- A prescribed binary depth is feasible exactly up to its leaf budget,
    even if the only output is the existence of a stop. -/
theorem feasible (h n : Nat) : (∃ c : LaneCircuit Tile, c.depth ≤ h ∧
    ∀ xs, (c.run xs).closed = flag n xs) ↔ n ≤ 2^h := by
  constructor
  · rintro ⟨c,dep,law⟩
    exact Nat.le_trans (lower c Tile.closed law).2.1 (Nat.pow_le_pow_right (by decide) dep)
  · intro hfit
    exact ⟨plan h 0 n,(row h 0 n hfit missed).2.2.1,upper hfit⟩

theorem full : (plan 4 0 9).probes = List.range 9 ∧
    (plan 4 0 9).depth = 4 ∧ (plan 4 0 9).joins = 8 := by decide +kernel

theorem nine (c : LaneCircuit α) (out : α → Bool)
    (law : ∀ xs, out (c.run xs) = flag 9 xs) :
    9 ≤ c.probes.length ∧ 4 ≤ c.depth ∧ 8 ≤ c.joins := by
  obtain ⟨p,d,w⟩ := lower c out law
  refine ⟨p,?_,by omega⟩
  by_cases h : c.depth ≤ 3
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  · omega

end RCompress.Wire.Varint.Stream.Network

namespace RCompress.Wire.Varint.Stream.Network.Enumeration

/-- Independent oracle, preserving all ordered binary associations and
    their multiplicities. Entries record only (depth, binary operators). -/
def all : Nat → Nat → List (Nat × Nat)
  | _, 0 | _, 1 => [(0,0)]
  | 0, _+2 => []
  | fuel+1, n+2 =>
    (List.range (n+1)).flatMap fun j =>
      (all fuel (j+1)).flatMap fun l =>
        (all fuel (n+1-j)).map fun r => (max l.1 r.1+1,l.2+r.2+1)

def height (n : Nat) := if n ≤ 1 then 0 else (n-1).log2 + 1

def patterned (v i : Nat) : UInt8 :=
  UInt8.ofNat ((v*43+i*37)%128 + if v.testBit i then 128 else 0)

end RCompress.Wire.Varint.Stream.Network.Enumeration
