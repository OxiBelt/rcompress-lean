import RCompress.Formats.Zstd.StagedSource

namespace RCompress.Experiments.StageTie
open Zstd BitPath

def bytes : Bytes := [0,0,0,1,0,0,0,1,0,0,0,0,0]
def direct := BitPath.full 31
def shared := Stage.source 131071 131072 31 131071
def a : List LZ.Token := [.lit 0,.lit 0,.lit 0,.lit 1,.copy 4 7,.lit 0,.lit 0]
def b : List LZ.Token := [.lit 0,.lit 0,.lit 0,.lit 1,.copy 4 5,.copy 1 4]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem choices : direct.tokens bytes = a ∧ shared.tokens bytes = b := by decide +kernel

theorem same_bits : score a = 67 ∧ score b = 67 := by decide +kernel

def first : Bytes := [40,181,47,253,0,56,101,0,0,48,0,0,0,1,0,0,1,0,103,142,8]
def second : Bytes := [40,181,47,253,0,56,101,0,0,32,0,0,0,1,2,0,184,0,95,142,8]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem distinct :
    Group.frame (Group.engine direct false) 64 bytes = first ∧
    Group.frame (Group.engine shared false) 64 bytes = second ∧ first ≠ second := by
  decide +kernel

end RCompress.Experiments.StageTie
