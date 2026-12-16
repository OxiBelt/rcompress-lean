import RCompress.Formats.Deflate.Coupled.WindowEndpoints
import RCompress.Formats.Deflate.Coupled.ByteOptimum

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

def chooseFrom (r : Range) :=
  if r.lo.val ≤ r.hi.val then some (best r) else none

def choose (xs : Bytes) := chooseFrom (bounds xs)

variable {xs : Bytes} {a : Window}

theorem skip : choose xs = none ↔ ¬ ∃ a, Within a xs := by
  rw [exists_window,choose,chooseFrom]
  split <;> simp [*]

theorem chosen (h : choose xs = some a) :
    Within a xs ∧ ∀ b, Within b xs → (store a xs).size ≤ (store b xs).size := by
  rw [choose,chooseFrom] at h
  split at h
  next live =>
    cases h
    refine ⟨(feasible xs _).mp (member live),?_⟩
    intro b valid
    rw [(allocation _ _).1,(allocation _ _).1]
    have := minimum valid
    omega
  next => contradiction

theorem costed {b : Window} (ok : Within b xs) :
    ∃ a, choose xs = some a ∧ Within a xs ∧
      (store a xs).size ≤ (tier b).bytes + xs.length/2+1 := by
  cases e : choose xs with
  | none => exact (skip.mp e ⟨b,ok⟩).elim
  | some a =>
    obtain ⟨live,best⟩ := chosen e
    exact ⟨a,rfl,live,by rw [← (allocation _ _).1];exact best b ok⟩

theorem single (x : UInt8) : ∃ a, choose [x] = some a ∧
    (compact a ↔ Band.Region x.toNat) := by
  let b := (restrict x).lo
  have live : Within b [x] := by
    simp only [Within,List.forall_mem_singleton,b,restrict,contains]
    omega
  obtain ⟨a,h,yes,price⟩ := costed live
  refine ⟨a,h,fun ok => covers ok (yes x List.mem_cons_self),?_⟩
  intro region
  obtain ⟨lo,hit⟩ := (find (x := x)).mp region
  let i : Fin 6 := ⟨Band.rank x.toNat,lo⟩
  have on : Within (origin i.val) [x] := by simpa [Within] using hit
  have best := (chosen h).2 _ on
  rw [(allocation _ _).1,(allocation _ _).1] at best
  have amount := (span _).2.2.mpr (origins i)
  apply (span a).2.2.mp
  have := (span a).1
  omega

end RCompress.Deflate.Coupled.Nibble
