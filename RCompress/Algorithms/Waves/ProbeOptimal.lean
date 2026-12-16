import RCompress.Algorithms.Waves.ProbeTrade

namespace RCompress.LZ.Wave.Joint.Probe.Oracle
variable {n : Nat} (h a : Nat) (xs : List (Input n))

def Attains (p : Nat × Nat) := ∃ t : Tree n, t.Exact ∧ score h a t xs = p

def Minimal (p : Nat × Nat) :=
  Attains h a xs p ∧ ∀ q, Attains h a xs q → Under q p → q = p

theorem efficient (p : Nat × Nat) :
    p ∈ (front h a xs).map Offer.value ↔ Minimal h a xs p := by
  have done := exact h a xs
  constructor
  · intro seen
    obtain ⟨z,hit,rfl⟩ := List.mem_map.mp seen
    obtain ⟨ok,eq⟩ := done.valid z hit
    refine ⟨⟨_,ok,eq.symm⟩,?_⟩
    rintro q ⟨t,legal,rfl⟩ better
    obtain ⟨u,mem,le⟩ := done.covers ⟨t,score h a t xs⟩ ⟨legal,rfl⟩
    have same : u = z := (order n).unique done.separate mem hit (Under.trans le better)
    subst u
    exact Under.eq better le
  · rintro ⟨⟨t,valid,rfl⟩,opt⟩
    obtain ⟨u,seen,le⟩ := done.covers ⟨t,score h a t xs⟩ ⟨valid,rfl⟩
    obtain ⟨ok,eq⟩ := done.valid u seen
    exact List.mem_map.mpr ⟨u,seen,opt u.value ⟨_,ok,eq.symm⟩ le⟩

theorem worst (t : Tree n) (m : Nat) :
    (score h a t xs).1 ≤ m ↔ ∀ x ∈ xs, Regret h a t x ≤ m := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih => rw [score,List.forall_mem_cons];exact Nat.max_le.trans (and_congr Iff.rfl ih)

theorem floor_point {n : Nat} :
    ∃ z ∈ front h a (all n), z.value.1 = min h (n*a) := by
  have done := exact h a (all n)
  let t := choose n h a
  have peak : (score h a t (all n)).1 ≤ min h (n*a) :=
    (worst ..).mpr (fun x _ => upper h a x)
  obtain ⟨z,hit,le⟩ := done.covers ⟨t,score h a t (all n)⟩ ⟨Probe.correct h a n,rfl⟩
  obtain ⟨yes,price⟩ := done.valid z hit
  obtain ⟨x,hard⟩ := unavoidable h a yes
  have passes := (worst h a (all n) z.tree z.value.1).mp
    (Nat.le_of_eq (congrArg Prod.fst price.symm)) x (full x)
  exact ⟨z,hit,Nat.le_antisymm (Nat.le_trans le.1 peak) (Nat.le_trans hard passes)⟩

end RCompress.LZ.Wave.Joint.Probe.Oracle
