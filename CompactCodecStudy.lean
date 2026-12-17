import Experiments.OCShapeStudy
import Experiments.OCSharpStudy
import Experiments.OCOnlyStudy
import Experiments.OCZstdStudy
import Experiments.OCFramesStudy
import Experiments.OCPacketStudy
import Experiments.OCInflateStudy
import Experiments.OCWrapStudy

/-- Run one independently reproducible experiment. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["OCShape"] => Experiments.OCShapeStudy.run
  | ["OCSharp"] => Experiments.OCSharpStudy.run
  | ["OCOnly"] => Experiments.OCOnlyStudy.run
  | ["OCZstd"] => Experiments.OCZstdStudy.run
  | ["OCFrames"] => Experiments.OCFramesStudy.run
  | ["OCPacket"] => Experiments.OCPacketStudy.run
  | ["OCInflate"] => Experiments.OCInflateStudy.run
  | ["OCWrap"] => Experiments.OCWrapStudy.run
  | _ => throw <| IO.userError "Choose OCShape, OCSharp, OCOnly, OCZstd, OCFrames, OCPacket, OCInflate, OCWrap."
