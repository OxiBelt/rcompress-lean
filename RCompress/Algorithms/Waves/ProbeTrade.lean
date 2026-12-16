import RCompress.Algorithms.Waves.PreorderPruning
import RCompress.Algorithms.Waves.DirectObjective
import RCompress.Algorithms.Waves.ProbeSavings

namespace RCompress.LZ.Wave.Joint.Probe.Oracle

variable {n : Nat} (h a : Nat)

/-- Maximum and sum of additive regret, with multiplicity inside this workload. -/
def score (h a : Nat) (t : Tree n) : List (Input n) → Nat × Nat
  | [] => (0,0)
  | x::xs =>
    let f := score h a t xs
    let v := Regret h a t x
    (max v f.1,v+f.2)

structure Offer (n : Nat) where
  tree : Tree n
  value : Nat × Nat

def order (n : Nat) : Preference (Offer n) where
  le x y := Under x.value y.value
  dec _ _ := inferInstance
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans := Under.trans

variable (xs : List (Input n))

def Good (z : Offer n) := z.tree.Exact ∧ z.value = score h a z.tree xs
def table := (library n).map fun t => Offer.mk t (score h a t xs)
def front := (order n).prune (table h a xs)

theorem weak {t u : Tree n} (low : ∀ x, Regret h a u x ≤ Regret h a t x) :
    Under (score h a u xs) (score h a t xs) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons x xs ih =>
    have one := low x
    obtain ⟨left,right⟩ := ih
    simp only [score,Under]
    exact ⟨by omega,Nat.add_le_add one right⟩

theorem exact : (order n).Frontier (Good h a xs) (front h a xs) := by
  apply Preference.prune_ok
  · intro z live
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp live
    exact ⟨correct mem,rfl⟩
  · rintro z ⟨ok,eq⟩
    obtain ⟨u,hit,better⟩ := saves ok
    refine ⟨_,List.mem_map.mpr ⟨u,hit,rfl⟩,?_⟩
    change Under (score h a u xs) z.value
    rw [eq]
    exact weak h a xs (better h a)

theorem no_repeat {z : Offer n} (mem : z ∈ front h a xs) (x : Input n) :
    (z.tree.path x).Nodup ∧ (z.tree.path x).length ≤ n+1 := by
  obtain ⟨t,hit,rfl⟩ := List.mem_map.mp (((order n).basic (table h a xs)).valid _ mem)
  exact bounded hit x

end RCompress.LZ.Wave.Joint.Probe.Oracle
