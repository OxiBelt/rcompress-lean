import RCompress.Formats.Zstd.Templates.Schedule.Robust.AlternatingCharges

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

namespace Cycle

def rounds : Nat → Nat → Batches
  | 0,d => List.replicate (d+1) pad
  | k+1,d => moveLow::renew::rounds k d

def source (cuts : Nat) : Batches :=
  if cuts = 0 then [pad] else buyHigh :: rounds ((cuts-1)/2) ((cuts-1)%2)

theorem extent (k d : Nat) :
    (rounds k d).length = 2*k+d+1 ∧ (rounds k d).isEmpty = false := by
  induction k with
  | zero => simp [rounds,List.replicate_succ]
  | succ k ih => simp only [rounds,List.length_cons,ih.1,List.isEmpty_cons,and_true];omega

theorem total (cuts : Nat) : (source cuts).length = cuts+1 := by
  rw [source];split
  · simp_all
  · rw [List.length_cons,(extent ..).1];omega

theorem combine (p : List Bytes) (ps : Batches) :
    baseline (jobs (p::ps).flatten) = baseline (jobs p)+baseline (jobs ps.flatten) := by
  simp only [List.flatten_cons,jobs,baseline,List.map_append,List.sum_append]

theorem padding (d : Nat) :
    (stream 6 (some 240) (List.replicate d pad)).cost =
      baseline (jobs (List.replicate d pad).flatten) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ,combine,stream]
    simp only [(lastStep _).1,(lastStep _).2,prices.2.2.2,ih]

theorem accumulated (k d : Nat) :
    (stream 6 (some 240) (rounds k d)).cost = baseline (jobs (rounds k d).flatten)+3*k := by
  induction k with
  | zero => simp [rounds,padding]
  | succ k ih =>
    rw [rounds,combine,combine,stream]
    simp only [List.isEmpty_cons,secondStep.1,secondStep.2]
    rw [stream]
    simp only [(extent k d).2,thirdStep.1,thirdStep.2,ih,prices.2.1,prices.2.2.1]
    omega

theorem equality (cuts : Nat) :
    (stream 6 none (source cuts)).cost =
      baseline (jobs (source cuts).flatten)+expansion cuts := by
  rw [source,expansion];split
  · decide +kernel
  · rw [combine,stream]
    simp only [(extent ..).2,firstStep.1,firstStep.2,prices.1,accumulated]
    omega

theorem ready (cuts : Nat) : Ready (source cuts) ∧ Fits (source cuts).flatten := by
  have good (k d : Nat) : Ready (rounds k d) ∧ Fits (rounds k d).flatten := by
    induction k with
    | zero =>
      constructor
      · intro p h
        obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
        decide
      · intro p h
        obtain ⟨w,m,h⟩ := List.mem_flatten.mp h
        rw [rounds] at m
        obtain ⟨_,rfl⟩ := List.mem_replicate.mp m
        simp [pad] at h;subst p;decide
    | succ k ih =>
      rw [rounds]
      simp only [Ready,List.forall_mem_cons,List.flatten_cons]
      exact ⟨⟨by decide,by decide,ih.1⟩,appFits (by simp [Fits,moveLow])
        (appFits (by simp [Fits,renew]) ih.2)⟩
  rw [source];split
  · simp [Ready,Fits,pad]
  · rw [Ready,List.forall_mem_cons,List.flatten_cons]
    exact ⟨⟨by decide,(good _ _).1⟩,appFits (by simp [Fits,buyHigh,costly]) (good _ _).2⟩

end Cycle

end Robust

end RCompress.Zstd.Templates.Schedule
