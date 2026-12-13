import RCompress.Algorithms.Demand.DemandSeals

namespace RCompress.LZ.Demand.Hazard

def twin (d l : Nat) : List Token := [.copy d l,.copy 1 3]

def direct (limit : Limits) (h : Bytes) (tokens : List Token) :=
  (prepare limit 0 h.length 6 tokens).map fun (i,s) => (i,s.plan)

def examplePlan : List Query :=
  [⟨4,.copy 4 3,3⟩,⟨4,.copy 4 3,2⟩,⟨7,.copy 1 3,3⟩]

open Std

theorem pop {b k : Nat} {s : Set} (mem : k ∈ s) (greatest : ∀ i ∈ s, i ≤ k)
    (gt : b < k) : (carve b s).2 = k::(carve b (s.erase k)).2 := by
  have e : s.max? = some k := TreeSet.max?_eq_some_iff_mem_and_forall.mpr
    ⟨mem,fun i h => (LawfulOrderOrd.isLE_compare ..).mpr (greatest i h)⟩
  rw [carve]
  split
  next => grind
  next _ h => obtain rfl := Option.some.inj (h.symm.trans e);rw [ite_eq_left gt]

theorem stop {b : Nat} {s : Set} (ok : ∀ i ∈ s, i ≤ b) : (carve b s).2 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x m
  obtain ⟨mem,gt⟩ := (partition _ _ x).2.mp m
  exact Nat.not_le_of_gt gt (ok x mem)

theorem actual :
    direct ⟨4,3,3⟩ [1,2,3,4] (twin 4 3) = some (10,examplePlan) := by
  let z : Script := ⟨last 10,[]⟩
  let t := advance 0 7 (.copy 1 3) z
  have a : (carve 7 z.need).2 = [10] := by
    rw [pop (last_iff.mpr rfl) (fun _ x => Nat.le_of_eq (last_iff.mp x)) (by decide)]
    rw [stop (by simp [TreeSet.mem_erase,last_iff];grind)]
  have inputs (i : Nat) : i ∈ t.need ↔ i = 6 ∨ i = 7 := by
    simp [t,grows,z,last_iff,atPos,Query.needs];grind
  have b : (carve 4 t.need).2 = [7,6] := by
    rw [pop ((inputs 7).mpr (.inr rfl)) (by simp only [inputs];grind) (by decide)]
    have e (i : Nat) : i ∈ t.need.erase 7 ↔ i = 6 := by
      simp [TreeSet.mem_erase,inputs];omega
    rw [pop ((e 6).mpr rfl) (by simp only [e];grind) (by decide)]
    rw [stop (by simp [TreeSet.mem_erase,inputs];grind)]
  change some (10,(advance 0 4 (.copy 4 3) t).plan) = some (10,examplePlan)
  have endAt : t.plan = [⟨7,.copy 1 3,3⟩] := by simp only [t,advance,a];rfl
  simp only [advance,b,endAt]
  rfl

end RCompress.LZ.Demand.Hazard
