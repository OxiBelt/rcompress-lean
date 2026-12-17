import Experiments.NKFlipStudy
import Experiments.NKWireStudy
import Experiments.NKExclusiveStudy
import Experiments.NKClosingStudy
import Experiments.NKPolicyStudy
import Experiments.NKExtractStudy
import Experiments.NKCapStudy
import Experiments.NKPacketStudy
import Experiments.NKProbeStudy
import Experiments.NKStateMinStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NKFlip"] => Experiments.NKFlipStudy.run
  | ["NKWire"] => Experiments.NKWireStudy.run
  | ["NKExclusive"] => Experiments.NKExclusiveStudy.run
  | ["NKClosing"] => Experiments.NKClosingStudy.run
  | ["NKPolicy"] => Experiments.NKPolicyStudy.run
  | ["NKExtract"] => Experiments.NKExtractStudy.run
  | ["NKCap"] => Experiments.NKCapStudy.run
  | ["NKPacket"] => Experiments.NKPacketStudy.run
  | ["NKProbe"] => Experiments.NKProbeStudy.run
  | ["NKStateMin"] => Experiments.NKStateMinStudy.run
  | _ => throw <| IO.userError "Choose NKFlip, NKWire, NKExclusive, NKClosing, NKPolicy, NKExtract, NKCap, NKPacket, NKProbe, NKStateMin."
