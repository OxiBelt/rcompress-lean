import RCompress.Algorithms.Checkpoint.Variable.WidthSurcharge

namespace Experiments.NGDeltaStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "window,pattern,groups,zeroExtra,oneExtra,roomForError"
  for w in [8,16,32,64,128] do
    for mode in ["literal","near","mid","far","late"] do
      let mut groups := 0
      let mut one := 0
      let mut spare := 0
      for m in [1,3,7,16] do
        let ts := match mode with
          | "literal" => List.replicate m (Token.lit 1)
          | "near" => [Token.copy 1 m]
          | "mid" => [Token.copy (w/2) m,Token.copy w m]
          | "far" => [Token.copy w m]
          | _ => List.replicate 7 (Token.lit 1) ++ [Token.copy w m]
        for r in [0:w+1] do
          let extra := decide ((Credit.bill ts).seed < residual r ts)
          let size := bitCount r ts
          let room := decide (Variable.capacity r ts < 2^size)
          unless size == Checkpoint.bits w r ts + (if extra then 1 else 0) && room == extra do
            throw <| IO.userError "surcharge"
          if extra then one := one+1
          if room then spare := spare+1
          groups := groups+1
      IO.println s!"{w},{mode},{groups},{groups-one},{one},{spare}"

end Experiments.NGDeltaStudy
