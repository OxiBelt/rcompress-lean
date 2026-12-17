import RCompress.Algorithms.Checkpoint.Variable.PacketLanguage

namespace Experiments.NGVerifyStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "profile,credit,reach,bits,patterns,accepted,unused,success,invalid,limited"
  let p := Limits.mk 2 1 8
  for (name,ts,k,r) in [("reject",[Token.copy 3 1],1,0),("limit",[Token.copy 1 3],1,0),
      ("mixed",[Token.copy 2 1,Token.copy 1 3],1,0),("empty",[],0,0),
      ("short",[],0,1),("sparse",[Token.copy 2 1],1,0),("wide",[],0,2),
      ("tagged",[Token.copy 1 1],1,2)] do
    let width := allBits p r k ts
    let mut ok := 0
    let mut bad := 0
    let mut limit := 0
    let mut unused := 0
    for i in [0:2^width] do
      let bs := Wire.low width i
      match Variable.verify p r k ts bs with
      | none => unused := unused+1
      | some (.ok _) => ok := ok+1
      | some (.error .invalid) => bad := bad+1
      | some (.error .outputLimit) => limit := limit+1
    let accepted := ok+bad+limit
    unless accepted == total p r k ts do throw <| IO.userError "code language"
    IO.println s!"{name},{k},{r},{width},{2^width},{accepted},{unused},{ok},{bad},{limit}"

end Experiments.NGVerifyStudy
