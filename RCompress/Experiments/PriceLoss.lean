import RCompress.Cost.ZstdGuarantee

namespace RCompress.Experiments.PriceLoss
open Zstd LZ

def bytes : Bytes := [0,1,2,3,4,5,6,0,1,2,4,5,6,0,1,2,3,4]
def seed := ([0,1,2,3,4,5,6] : Bytes).map Token.lit
def cheapest := seed ++ [.copy 7 3,.copy 6 4,.copy 13 4]
def shorter := seed ++ [.copy 7 3,.copy 6 6,.lit 3,.lit 4]

def model := Estimate.source 131072 31 131071
def baseline := Group.greedy 31 131071

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem choices : model.tokens bytes = cheapest ∧ baseline.tokens bytes = shorter := by
  decide +kernel

theorem scores : Bellman.sum Estimate.price cheapest = 2594 ∧
    Bellman.sum Estimate.price shorter = 2619 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem wire : Estimate.serialized cheapest = 18 ∧ Estimate.serialized shorter = 17 := by
  decide +kernel

theorem gap :
    (Group.pick (Group.engine model false) noTracks bytes true).1.bytes.length = 21 ∧
    (Group.pick (Group.engine baseline false) noTracks bytes true).1.bytes.length = 20 := by
  have plain : (selectBlock true bytes).payload.length = 18 := by decide +kernel
  have estimated : Estimate.trial model bytes = 18 := by
    change Estimate.serialized (model.tokens bytes) = 18
    rw [choices.1,wire.1]
  have greedy : Estimate.trial baseline bytes = 17 := by
    change Estimate.serialized (baseline.tokens bytes) = 17
    rw [choices.2,wire.2]
  rw [Group.pick_size,Group.pick_size,Estimate.trial_length,Estimate.trial_length,estimated,greedy,plain]
  decide

def binary : Bytes := [0,0,0,0,1,1,1,1,0,0,0,1,1,0,0]

def tied (n : Nat) : List Token :=
  [.lit 0,.copy 1 3,.lit 1,.copy 1 3,.copy 7 n,.copy 5 (7-n)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
theorem first_tie : model.tokens binary = tied 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
theorem tie_cost :
    Bellman.sum Estimate.price (tied 3) = 1992 ∧ Bellman.sum Estimate.price (tied 4) = 1992 ∧
    Estimate.serialized (tied 3) = 15 ∧ Estimate.serialized (tied 4) = 14 := by decide +kernel

theorem tie_legal : Expands Group.limits [] (tied 3) binary ∧
    Expands Group.limits [] (tied 4) binary := by
  rw [← LZ.decode_iff,← LZ.decode_iff]
  decide +kernel

end RCompress.Experiments.PriceLoss
