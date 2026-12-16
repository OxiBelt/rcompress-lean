import RCompress.Formats.Zstd.Joint.TrailingSweep
import RCompress.Formats.Zstd.Joint.SampleBound

namespace RCompress.Zstd.Joined.Stored.Compact.Context.Sweep
open Box

def insert (p : Peak) : List Peak → List Peak
  | [] => [p]
  | q::qs => if p.pos ≤ q.pos then p::q::qs else q::insert p qs

def tests (p : Peak) : List Peak → Nat
  | [] => 0
  | q::qs => if p.pos ≤ q.pos then 1 else 1+tests p qs

theorem placed (p : Peak) (xs : List Peak) :
    (insert p xs).Perm (p::xs) ∧ tests p xs ≤ xs.length := by
  induction xs with
  | nil => exact ⟨.refl _,Nat.zero_le _⟩
  | cons q qs ih =>
    rw [insert,tests,List.length_cons]
    split
    · exact ⟨.refl _,by omega⟩
    · exact ⟨(List.Perm.cons q ih.1).trans (List.Perm.swap _ _ _),by omega⟩

theorem order_insert (p : Peak) {xs : List Peak} (ok : Ordered xs) :
    Ordered (insert p xs) := by
  induction xs with
  | nil => simp [Ordered,insert]
  | cons q qs ih =>
    have ⟨less,tail⟩ := List.pairwise_cons.mp ok
    rw [insert]
    split
    next low =>
      exact List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr
        ⟨low,fun x h => Nat.le_trans low (less x h)⟩,ok⟩
    next high =>
      refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
      intro z hit
      rcases List.mem_cons.mp ((placed p qs).1.mem_iff.mp hit) with eq|mem
      · subst z;omega
      · exact less _ mem

def sort : List Peak → List Peak
  | [] => []
  | x::xs => insert x (sort xs)

def sorting : List Peak → Nat
  | [] => 0
  | x::xs => tests x (sort xs) + sorting xs

theorem sorted (xs : List Peak) : (sort xs).Perm xs ∧ Ordered (sort xs) ∧
    2*sorting xs + xs.length ≤ xs.length*xs.length := by
  induction xs with
  | nil => exact ⟨.nil,.nil,Nat.le_refl _⟩
  | cons x xs ih =>
    have ⟨perm,le⟩ := placed x (sort xs)
    rw [ih.1.length_eq] at le
    refine ⟨perm.trans (List.Perm.cons _ ih.1),order_insert _ ih.2.1,?_⟩
    simp only [sorting,List.length_cons,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega

def check (i : Nat) (t : Table) (credit : Int) :=
  run credit (sort (limits i t)) t.ps

theorem check_iff {i : Nat} {t : Table} {credit : Int} (ok : Ordered t.ps) :
    (check i t credit).1 ↔ Checks i t credit := by
  have h := sorted (limits i t)
  rw [check,exact h.2.1 ok,← enough]
  simp only [Safe,h.1.mem_iff]

theorem given (u : Bool) (i : Nat) (x y : Ledger) : Ordered (cache u i x y).ps := by
  rw [Ordered,cache]
  simp only [List.pairwise_map]
  exact (Pending.Merge.order ..).imp (fun h => Nat.le_of_lt h)

def decideAt (u : Bool) (i : Nat) (x y : Ledger) :=
  accept u i x y &&
    (decide (i < 4) || (check i (cache u i x y) (difference x y)).1)

theorem decision {i : Nat} {u : Bool} {x y : Ledger} : decideAt u i x y ↔ Lower u i x y := by
  rw [← fast_iff,fast,decideAt]
  simp only [Bool.and_eq_true,Bool.or_eq_true,projection,check_iff (given ..)]

theorem work (u : Bool) (i : Nat) (x y : Ledger) (credit : Int) :
    let t := cache u i x y
    t.ls.length*t.cs.length ≤ 15 ∧ sorting (limits i t) ≤ 10 ∧
    (check i t credit).2 ≤ 78 := by
  let t := cache u i x y
  obtain ⟨a,b,c,_⟩ := elements u i x y
  have five : (limits i t).length ≤ 5 := Nat.le_trans (fewer i t) a
  have ⟨perm,_,costSort⟩ := sorted (limits i t)
  refine ⟨Nat.mul_le_mul a b,?_,?_⟩
  · change sorting (limits i t) ≤ 10
    have le := Nat.mul_le_mul five five
    have reverse := Nat.mul_le_mul_left (limits i t).length five
    rw [Nat.mul_comm] at reverse
    omega
  · apply Nat.le_trans (cost ..)
    rw [perm.length_eq]
    exact Nat.add_le_add five c

end RCompress.Zstd.Joined.Stored.Compact.Context.Sweep
