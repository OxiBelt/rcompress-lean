import RCompress.Formats.Zstd.Templates.Schedule.Robust.ActiveExits

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

structure Pair where
  lead : State
  height : Nat
  next : Nat
  deriving Repr, DecidableEq, BEq

def vote (f : State → Nat) (p : Pair) (t : State) : Pair :=
  if t = p.lead then p else
    let h := f t
    if p.height < h then ⟨t,h,p.height⟩ else {p with next := max p.next h}

structure Ranked (f : State → Nat) (seen : List State) (p : Pair) : Prop where
  mem : p.lead ∈ seen
  value : p.height = f p.lead
  winner : ∀ a ∈ seen, f a ≤ p.height
  rival : ∀ k, p.next ≤ k ↔ ∀ a ∈ seen, p.lead ≠ a → f a ≤ k

variable {f : State → Nat} {xs : List State} {p : Pair}

theorem add (h : Ranked f xs p) (t : State) : Ranked f (t::xs) (vote f p t) := by
  rw [vote]
  split
  next eq =>
    subst t
    refine ⟨List.mem_cons_self,h.value,List.forall_mem_cons.mpr ⟨Nat.le_of_eq h.value.symm,h.winner⟩,?_⟩
    intro k
    rw [h.rival,List.forall_mem_cons]
    simp
  next ne =>
    dsimp only
    split
    next bigger =>
      refine ⟨List.mem_cons_self,rfl,List.forall_mem_cons.mpr ⟨Nat.le_refl _,?_⟩,?_⟩
      · exact fun a hit => Nat.le_trans (h.winner a hit) (Nat.le_of_lt bigger)
      · intro k
        constructor
        · intro le
          rw [List.forall_mem_cons]
          exact ⟨fun e => (e rfl).elim,fun a hit _ => Nat.le_trans (h.winner a hit) le⟩
        · intro upper
          exact Nat.le_trans (Nat.le_of_eq h.value) (upper _ (List.mem_cons_of_mem _ h.mem) ne)
    next smaller =>
      refine ⟨List.mem_cons_of_mem _ h.mem,h.value,
        List.forall_mem_cons.mpr ⟨Nat.le_of_not_gt smaller,h.winner⟩,?_⟩
      intro k
      dsimp only
      rw [List.forall_mem_cons,← h.rival]
      have yes : p.lead ≠ t := Ne.symm ne
      exact ⟨fun u => ⟨fun _ => by omega,by omega⟩,fun ⟨u,v⟩ => by have := u yes;omega⟩

theorem collect (h : Ranked f xs p) (more : List State) :
    Ranked f (more.reverse++xs) (more.foldl (vote f) p) := by
  induction more generalizing p xs with
  | nil => exact h
  | cons t ts ih =>
    rw [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (add h t)

def rank (f : State → Nat) (xs : List State) := xs.foldl (vote f) ⟨none,f none,0⟩

theorem ranked (f : State → Nat) (xs : List State) : Ranked f (xs.reverse++[none]) (rank f xs) := by
  apply collect
  exact ⟨List.mem_cons_self,rfl,by simp,by simp⟩

end Robust

end RCompress.Zstd.Templates.Schedule
