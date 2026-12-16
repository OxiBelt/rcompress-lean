import RCompress.Formats.Zstd.Joint.PendingSearch

namespace RCompress.Zstd.Joined.Pending.Policy
open LZ LZ.Wave Schedule

/-- Summarize all comparison pairs at one horizon before varying a cutoff. -/
structure Bucket where
  horizon : Nat
  late : Nat
  probes : Nat
  opens : Nat
  deriving Repr, Inhabited

def needs (p : Entry × Entry) : Bool :=
  decide (Direct.Back.Better p.1.back p.2.back) && (Guard.early p.1.code p.2.code).isNone

def record (i : Nat) (pairs : List (Entry × Entry)) : Bucket :=
  ⟨i,(pairs.map (charge 73 i)).sum,(pairs.map (charge 0 i)).sum,(pairs.filter needs).length⟩

def useMerge (k i : Nat) : Bool := decide (min k 73 ≤ i)

def Bucket.point (b : Bucket) (k : Nat) :=
  if useMerge k b.horizon then (b.probes,b.opens) else (b.late,0)

theorem perPair (k i : Nat) (p : Entry × Entry) :
    charge k i p = if useMerge k i then charge 0 i p else charge 73 i p := by
  by_cases yes : min k 73 ≤ i
  · simp [charge,Merge.effort,Merge.choose,useMerge,yes,Nat.not_lt.mpr yes]
  · have short := Nat.lt_of_not_ge yes
    have small : i < 73 := by omega
    simp [charge,Merge.effort,Merge.choose,useMerge,yes,small,short]

theorem summarizes (i k : Nat) (pairs : List (Entry × Entry)) :
    ((record i pairs).point k).1 = (pairs.map (charge k i)).sum := by
  have h : charge k i = if useMerge k i then charge 0 i else charge 73 i := by
    funext p
    rw [perPair];split <;> rfl
  rw [h]
  simp only [Bucket.point,record]
  by_cases c : useMerge k i <;> simp [c]

def workload (r : Request) (small : r.source.length ≤ 131072) (wide : 0 < r.width) :=
  let n := r.source.length
  let sel := selector r small
  let tab := (scheduled 0 r small wide).build sel (n+1) (n+1)
  (List.range n).map fun i =>
    let pool := sel.expand i (fun j => tab.read [] (j+1))
    record i (((firstBack 0 i).audit pool).2)

def price (bs : List Bucket) (k : Nat) :=
  ((bs.map fun b => (b.point k).1).sum,(bs.map fun b => (b.point k).2).sum)

def lower (bs : List Bucket) : Preference Nat where
  le a b := (price bs a).1 ≤ (price bs b).1 ∧ (price bs a).2 ≤ (price bs b).2
  dec _ _ := inferInstance
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans x y := ⟨Nat.le_trans x.1 y.1,Nat.le_trans x.2 y.2⟩

def frontier (bs : List Bucket) := (lower bs).prune (List.range 74)

theorem saturated (bs : List Bucket) (k : Nat) : price bs (min k 73) = price bs k := by
  simp [price,Bucket.point,useMerge,Nat.min_assoc]

theorem optimal (bs : List Bucket) : (lower bs).Frontier (fun _ => True) (frontier bs) := by
  apply (lower bs).prune_ok (fun _ _ => trivial)
  intro k _
  refine ⟨min k 73,List.mem_range.mpr (by omega),?_⟩
  simp [lower,saturated]

end RCompress.Zstd.Joined.Pending.Policy
