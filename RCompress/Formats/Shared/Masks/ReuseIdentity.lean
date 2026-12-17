import RCompress.Formats.Shared.Masks.SlotLedger
import RCompress.Formats.Shared.Masks.StagedBindings

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

def saved (l : Library) (x : Need) (xs : List Need) :=
  charge l x.key (min x.limit (demand xs x.key))

def reuse (l : Library) : List Need → Nat
  | [] => 0
  | x::xs => saved l x xs + reuse l xs

def standalone (l : Library) (xs : List Need) :=
  (xs.map fun x => charge l x.key x.limit).sum

theorem outside (l : Library) (x : Need) (xs : List Need) {k : Nat} (le : k ≤ x.key) :
    extent l (demand (x::xs)) k = extent l (demand xs) k := by
  apply equalTo
  intro i h
  rw [demand,ite_eq_right (by omega : x.key ≠ i)]

theorem one (l : Library) (x : Need) (xs : List Need) {k : Nat} (lt : x.key < k) :
    extent l (demand (x::xs)) k + saved l x xs =
      extent l (demand xs) k + charge l x.key x.limit := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [next,next]
    by_cases eq : x.key = k
    · subst k
      rw [outside l x xs (Nat.le_refl _),demand,ite_eq_left rfl,saved]
      rcases Nat.le_total x.limit (demand xs x.key) with a|b
      · rw [Nat.min_eq_left a,Nat.max_eq_right a]
      · rw [Nat.min_eq_right b,Nat.max_eq_left b];omega
    · have h := ih (by omega)
      rw [demand,ite_eq_right eq]
      omega

theorem identity (l : Library) (xs : List Need) (ok : ∀ x ∈ xs, x.key < l.count) :
    footprint l xs + reuse l xs = standalone l xs := by
  induction xs with
  | nil => rw [footprint,zero];rfl
  | cons x xs ih =>
    have a := one l x xs (ok x List.mem_cons_self)
    have b := ih fun y h => ok y (List.mem_cons_of_mem _ h)
    simp only [footprint,reuse,standalone,List.map_cons,List.sum_cons] at b ⊢
    omega

theorem requestBound (l : Library) (policy : Policy) (bs : List Binding) :
    ∀ x ∈ requests l policy bs, x.key < l.count := by
  intro x mem
  obtain ⟨⟨b,i⟩,_,rfl⟩ := List.mem_map.mp mem
  exact l.keyBound b

theorem noMore (m : Tile.Layout) (l : Library) (policy : Policy) (bs : List Binding) :
    let xs := requests l policy bs
    slots (allocate m l xs) ≤ standalone l xs := by
  have eq := identity _ _ (requestBound l policy bs)
  simp only [physical]
  omega

theorem bound (l : Library) (xs : List Need) {k : Nat} (small : ∀ x ∈ xs, x.limit ≤ k) :
    standalone l xs ≤ xs.length * (28*k) := by
  induction xs with
  | nil => simp [standalone]
  | cons x xs ih =>
    have a := small x List.mem_cons_self
    have b := perSlot l x.key x.limit
    have c := ih fun y mem => small y (List.mem_cons_of_mem x mem)
    simp only [standalone,List.map_cons,List.length_cons,List.sum_cons,Nat.succ_mul] at c ⊢
    omega

theorem fileBound {t : Tables} (ok : t.Valid) (s : Standard) (m : Tile.Layout)
    (policy : Policy) {k : Nat} (fits : ∀ i b, policy i b ≤ k) :
    let l := library s t
    slots (allocate m l (requests l policy t.map.pairs)) ≤ 1792*k := by
  let l := library s t
  have small (x) (mem : x ∈ requests l policy t.map.pairs) : x.limit ≤ k := by
    obtain ⟨⟨b,i⟩,_,rfl⟩ := List.mem_map.mp mem
    exact fits i b
  have a := bound l _ small
  rw [requestSize] at a
  have b := Nat.mul_le_mul_right (28*k) (Library.capacity s ok).2
  exact Nat.le_trans (noMore m l policy t.map.pairs) (Nat.le_trans a (Nat.le_trans b (by omega)))

end RCompress.Shared.Masks
