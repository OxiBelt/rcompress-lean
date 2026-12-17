import Experiments.NGFastStudy
import Experiments.NGPacketStudy
import Experiments.NGWholeStudy
import Experiments.NGPacketBitsStudy
import Experiments.NGPacketCheckStudy
import Experiments.NGStableStudy
import Experiments.NGVerifyStudy
import Experiments.NGOracleStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["NGFast"] => Experiments.NGFastStudy.run
  | ["NGPacket"] => Experiments.NGPacketStudy.run
  | ["NGWhole"] => Experiments.NGWholeStudy.run
  | ["NGPacketBits"] => Experiments.NGPacketBitsStudy.run
  | ["NGPacketCheck"] => Experiments.NGPacketCheckStudy.run
  | ["NGStable"] => Experiments.NGStableStudy.run
  | ["NGVerify"] => Experiments.NGVerifyStudy.run
  | ["NGOracle"] => Experiments.NGOracleStudy.run
  | _ => throw <| IO.userError "Choose NGFast, NGPacket, NGWhole, NGPacketBits, NGPacketCheck, NGStable, NGVerify, NGOracle."
