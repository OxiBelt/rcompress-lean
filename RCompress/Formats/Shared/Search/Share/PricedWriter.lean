import RCompress.Formats.Shared.Search.Share.ActivationOracle

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

namespace Pricing

def retain (p : Prices) (js : List Job) : Selection :=
  let keep := (families js).filter fun f =>
    let gain := (p f).gain (members js f)
    decide (0 < gain ∧ (p f).setup ≤ gain)
  fun j =>
    let f := j.shape.family
    if f ∈ keep then (p f).enabled j else (p f).closed j

def trainedTie (u : Weights) (targets : List Bytes) : Strategy := fun b n js =>
  retain (prices u b.size n targets) js

theorem retainOn {js : List Job} {f : Family} {j : Job}
    (mem : j ∈ members js f) (p : Prices) :
    retain p js j = (p f).keepTie (members js f) j := by
  obtain ⟨h,eq⟩ := byKey.mp mem
  have seen := familyKey.mpr ⟨_,h,eq⟩
  simp [retain,eq,seen,Tariff.keepTie]
  split <;> rfl

theorem tieCost (p : Prices) (js : List Job) :
    quote p js (retain p js) = quote p js (schedule p js) := by
  unfold quote
  congr 1
  apply List.map_congr_left
  intro f _
  rw [agreement (p f) (fun j h => retainOn h p),Tariff.identical,
    agreement (a := schedule p js) (p f) (fun j h => chosenOn h p)]

theorem tieOptimal (u : Weights) (targets : List Bytes) (b : Bank) (n : Nat)
    (js : List Job) (sel : Selection) :
    quote (prices u b.size n targets) js (trainedTie u targets b n js) ≤
      quote (prices u b.size n targets) js sel := by
  rw [trainedTie,tieCost]
  exact minimum ..

theorem continuousPolicy (b : Bank) (n : Nat) (targets : List Bytes)
    (js : List Job) (f : Family) (k : Nat) :
    active (trainedTie {} (batches targets k) b n js) (members js f) ↔
      sustained b.size (load n targets (members js f)) k := by
  have h := keepDemand b.size n targets k f (members js f)
  dsimp only at h
  rw [← h,uses,uses]
  refine exists_congr fun j => and_congr_right fun mem => ?_
  rw [trainedTie,retainOn mem]

theorem sameOutput (u v : Weights) (x y : List Bytes) (s : Standard)
    (large : Bool) (raw out : Bytes) :
    write (trained u x) s large raw out = write (trainedTie v y) s large raw out := by
  rw [sameFile _ fewer,sameFile (trainedTie v y) fewer]

end Pricing

end RCompress.Shared.Search.Share
