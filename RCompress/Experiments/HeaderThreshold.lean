import RCompress.Cost.ZstdExact

namespace RCompress.Experiments.HeaderThreshold
open Zstd LZ

def lead := (List.range 27).map (fun i => UInt8.ofNat (i+3))
def source : Bytes := lead ++ [0,0,1,0,0,1,0,0,1,0,1,0]

def common := lead.map Token.lit ++ [.lit 0,.lit 0,.lit 1]
def fewerBits := common ++ [.copy 3 7,.lit 1,.lit 0]
def fewerBytes := common ++ [.copy 3 6,.copy 2 3]

theorem valid : Expands Group.limits [] fewerBits source ∧
    Expands Group.limits [] fewerBytes source := by
  rw [← LZ.decode_iff,← LZ.decode_iff]
  decide +kernel

theorem bits : BitPath.score fewerBits = 277 ∧ BitPath.score fewerBytes = 278 ∧
    (Group.pool fewerBits).length = 32 ∧ (Group.pool fewerBytes).length = 30 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem wire :
    min (selectBlock true source).payload.length (Estimate.serialized fewerBits) = 39 ∧
    min (selectBlock true source).payload.length (Estimate.serialized fewerBytes) = 38 ∧
    BitPath.overhead source.length = 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chosen : (BitPath.full 64).tokens source = fewerBits := by decide +kernel

def alternative : Group.Source where
  tokens xs := if xs = source then fewerBytes else xs.map Token.lit
  valid xs := by
    split
    next eq => subst xs;exact valid.2
    next => exact LZ.literals ..

theorem tight :
    (Group.pick (Group.engine (BitPath.full 64) false) noTracks source true).1.bytes.length = 42 ∧
    (Group.pick (Group.engine Estimate.oracle false) noTracks source true).1.bytes.length = 41 := by
  have small : source.length ≤ 131072 := by decide +kernel
  have measure (p : Group.Source) :
      (Group.pick (Group.engine p false) noTracks source true).1.bytes.length =
        3 + min (selectBlock true source).payload.length (Estimate.serialized (p.tokens source)) := by
    rw [Group.pick_size,Estimate.trial_length];rfl
  have a := measure (BitPath.full 64)
  rw [chosen,wire.1] at a
  have b := measure alternative
  rw [show alternative.tokens source = fewerBytes by simp [alternative],wire.2.1] at b
  have le := Group.pick_mono (Estimate.oracle_covers alternative) noTracks noTracks source true small
  have bound := BitPath.block_bound (BitPath.full_favors 64 Estimate.oracle) noTracks noTracks
    true false small
  rw [wire.2.2] at bound
  omega

end RCompress.Experiments.HeaderThreshold
