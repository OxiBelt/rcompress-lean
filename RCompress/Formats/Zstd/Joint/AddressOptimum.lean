import RCompress.Formats.Zstd.Joint.AdaptiveLower

namespace RCompress.Zstd.Joined.Stored.Compact.Layout.SIMD
open Adaptive

def keys (base stride count : Nat) :=
  (List.range count).map fun j => base+(j+1)*stride

def tree (base : Nat) : List Nat → Tree
  | [] => .done base
  | w::ws =>
    let s := capacity ws
    .ask (keys base s w) fun mask => tree (base + mask.countP id * s) ws

def yes (g k : Nat) := decide (k ≤ g)

theorem simulated (g base : Nat) (ws : List Nat) :
    (tree base ws).run g = run (yes g) base ws := by
  induction ws generalizing base with
  | nil => rfl
  | cons w ws ih =>
    rw [tree,Tree.run,run,ih]
    simp only [flags,keys,mask,List.map_map,Function.comp_def,yes]

variable {ws : List Nat} {k d m n : Nat}

theorem paid (ok : Optimal.Fits k d m ws) (base g : Nat) :
    Tree.Fits k g d m (tree base ws) := by
  induction ws generalizing base d m with
  | nil => cases d <;> exact trivial
  | cons w ws ih =>
    obtain ⟨rfl,work,all⟩ := ok
    rw [List.sum_cons] at work
    rw [List.forall_mem_cons] at all
    rw [tree,List.length_cons,Tree.Fits]
    have eq : (keys base (capacity ws) w).length = w := by simp [keys]
    exact ⟨by omega,by omega,ih ⟨rfl,by omega,all.2⟩ _⟩

theorem distinguishes (fit : n ≤ capacity ws) : (tree 0 ws).Correct n := by
  intro g inside
  rw [simulated]
  exact result (fun _ => decide_eq_true_eq.to_iff) _ (Nat.zero_le _) (by omega)

def Attain (k d m n : Nat) :=
  ∃ t : Tree, t.Correct n ∧ ∀ g < n, Tree.Fits k g d m t

theorem exact : Attain k d m n ↔ n ≤ capacity (Optimal.plan k m d m) := by
  constructor
  · rintro ⟨t,correct,bound⟩
    exact Tree.upper correct bound (Nat.le_refl _)
  · intro bound
    exact ⟨_,distinguishes bound,fun _ _ =>
      paid (Optimal.feasible k d (Nat.le_refl _)) _ _⟩

theorem two_rounds :
    Attain 5 2 10 36 ∧ ¬Attain 6 2 10 37 ∧ Attain 6 2 11 37 := by
  simp only [exact]
  decide +kernel

theorem relax {g a b : Nat} {t : Tree} (ok : Tree.Fits k g d m t)
    (room : m ≤ b) (width : m ≤ a) : Tree.Fits a g d b t := by
  induction d generalizing t m b with
  | zero => cases t <;> simp_all [Tree.Fits]
  | succ d ih =>
    cases t with
    | done => trivial
    | ask ps next =>
      rw [Tree.Fits] at ok ⊢
      exact ⟨by omega,by omega,ih ok.2.2 (by omega) (by omega)⟩

theorem necessary (k m : Nat) :
    (Attain k 2 m 36 → 10 ≤ m) ∧ (Attain k 2 m 37 → 11 ≤ m) := by
  have fixed {n a : Nat} (ok : Attain k 2 m n) (small : m ≤ a) : Attain a 2 a n := by
    obtain ⟨t,exactTree,h⟩ := ok
    exact ⟨t,exactTree,fun g low => relax (h g low) small small⟩
  have bad : ¬Attain 9 2 9 36 ∧ ¬Attain 10 2 10 37 := by simp only [exact];decide +kernel
  exact ⟨fun ok => Nat.le_of_not_gt (fun low => bad.1 (fixed ok (by omega))),
    fun ok => Nat.le_of_not_gt (fun low => bad.2 (fixed ok (by omega)))⟩

end RCompress.Zstd.Joined.Stored.Compact.Layout.SIMD
