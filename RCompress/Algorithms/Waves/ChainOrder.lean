import RCompress.Algorithms.Waves.ShortcutLimit

namespace RCompress.LZ.Wave.Chain

/-- Reflexive closure of predecessor ancestry. -/
def Before (xs : List Op) (i j : Nat) := ∃ k, i = ancestor xs k j

variable {xs ys zs : List Op} {i j k : Nat}

theorem reflexive (xs : List Op) (i : Nat) : Before xs i i := ⟨0,rfl⟩

theorem Before.le (h : Before xs i j) : i ≤ j := by
  obtain ⟨n,rfl⟩ := h
  exact within ..

theorem Before.trans (x : Before xs i j) (y : Before xs j k) : Before xs i k := by
  obtain ⟨n,rfl⟩ := x
  obtain ⟨m,rfl⟩ := y
  exact ⟨m+n,(add ..).symm⟩

theorem farther (xs : List Op) {a b : Nat} (le : b ≤ a) (i : Nat) :
    Before xs (ancestor xs a i) (ancestor xs b i) :=
  ⟨a-b,by rw [← add,Nat.add_sub_cancel' le]⟩

structure Ordered (xs ys : List Op) : Prop where
  short : Shortens xs ys
  localStep : ∀ i, i ≤ xs.length → Before xs (parent ys (parent xs i)) (parent ys i)

def Ahead (xs ys zs : List Op) :=
  ∀ i, i ≤ xs.length → Before xs (parent zs i) (parent ys i)

theorem Ordered.ancestor (order : Ordered xs ys) (le : Before xs i j)
    (fit : j ≤ xs.length) : Before xs (parent ys i) (parent ys j) := by
  obtain ⟨n,rfl⟩ := le
  induction n with
  | zero => exact reflexive ..
  | succ n ih =>
    have h := order.localStep _ (Nat.le_trans (within xs n j) fit)
    exact h.trans ih

theorem compatible (order : Ordered xs ys) (relation : Ahead xs ys zs)
    (fit : i ≤ xs.length) (n : Nat) :
    Before xs (ancestor zs n i) (ancestor ys n i) := by
  induction n with
  | zero => exact reflexive ..
  | succ n ih =>
    have one := relation _ (Nat.le_trans (within zs n i) fit)
    exact one.trans (order.ancestor ih (Nat.le_trans (within ys n i) fit))

theorem limit (order : Ordered xs ys) (relation : Ahead xs ys zs)
    (fit : i ≤ xs.length) (m : Mode) : earliest zs m i ≤ earliest ys m i := by
  have eq : high zs (2^m.stages) i ≤ high ys (2^m.stages) i := by
    refine high_iff.mpr ?_
    intro x le
    exact Nat.le_trans (compatible order relation (Nat.le_trans le fit) _).le
      ((high_iff.mp (Nat.le_refl _)) _ le)
  rw [earliest,earliest];omega

end RCompress.LZ.Wave.Chain

namespace RCompress.LZ.Wave.Chain
open Shortens

theorem chain {i j n : Nat} (fit : j ≤ n) : Before (Profile.run n) i j ↔ i ≤ j := by
  constructor
  · exact Before.le
  · intro le
    exact ⟨j-i,by rw [Profile.run,steps 1 _ fit,Nat.mul_one,Nat.sub_sub_self le]⟩

theorem fromUnit {n : Nat} {ops : List Op} (size : ops.length = n)
    (causal : ∀ i : Fin (n+1), 0 < i.val → parent ops i < i.val) :
    Shortens (Profile.run n) ops := by
  refine ⟨List.length_replicate.trans size.symm,?_⟩
  intro i le
  rw [Profile.run,List.length_replicate] at le
  by_cases empty : i = 0
  · subst i;exact ⟨1,by decide,rfl⟩
  have pos : 0 < i := by omega
  have hit : parent ops i < i := causal ⟨i,Nat.lt_succ_of_le le⟩ pos
  exact ⟨i-parent ops i,by omega,by rw [Profile.run,steps 1 _ le,Nat.mul_one];omega⟩

theorem reversal : Shortens (Profile.run 4) pair ∧ Shortens (Profile.run 4) Shortens.farther ∧
    Ahead (Profile.run 4) pair Shortens.farther ∧ ¬ Ordered (Profile.run 4) pair := by
  have bad : Ahead (Profile.run 4) pair Shortens.farther := by
    have point : ∀ i : Fin 5, parent Shortens.farther i ≤ parent pair i := by decide +kernel
    intro i le
    have len : i ≤ 4 := le
    exact (chain (Nat.le_trans (parent_le pair _) len)).mpr (point ⟨_,Nat.lt_succ_of_le len⟩)
  refine ⟨fromUnit rfl (by decide +kernel),fromUnit rfl (by decide +kernel),bad,?_⟩
  intro order
  have h := limit order bad (i := 4) (by decide) ⟨4,1⟩
  rw [loss.2.2.2.2.2,loss.2.2.2.2.1] at h
  contradiction

end RCompress.LZ.Wave.Chain

namespace RCompress.LZ.Wave.Chain

variable {xs ys zs : List Op} {menu : List Mode} {tasks : List Task}

theorem prefixOK (order : Ordered xs ys) (relation : Ahead xs ys zs)
    (same : zs.length = xs.length) {e : Nat} (fit : e ≤ xs.length)
    (ok : Schedule menu (ys.take e) tasks) : Schedule menu (zs.take e) tasks := by
  induction e using Nat.strongRecOn generalizing tasks with
  | ind e ih =>
    by_cases empty : e = 0
    · subst e;simpa using ok
    have ly := order.short.length
    obtain ⟨i,m,p,yes,le,lt,head,rfl⟩ := lastAt ok (by omega) (by omega)
    have good := ih i lt (by omega) head
    exact finishAt good yes (by omega) (Nat.le_trans (limit order relation fit m) le) lt

theorem keeps (order : Ordered xs ys) (relation : Ahead xs ys zs)
    (same : zs.length = xs.length) (ok : Schedule menu ys tasks) : Schedule menu zs tasks := by
  have h := prefixOK (tasks := tasks) order relation same (Nat.le_refl _)
    (menu := menu) (by rw [order.short.length,List.take_length];exact ok)
  rwa [← same,List.take_length] at h

end RCompress.LZ.Wave.Chain
