import RCompress.Formats.Container.Profiles.WireInvolution

namespace Experiments.NKWireStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "tailOctets,files,syntax,malformed,headersChanged"
  let cases : List Bytes := [[],[0],[1,0],[1,99],[3,2,0,0],[0,3,2,0,0,0],[128],
    [128,0],[1,255],List.replicate 64 0]
  for payload in cases do
    let mut ok := 0
    let mut changes := 0
    for b in [0:256] do
      let xs := Frame.signature ++ b.toUInt8::payload
      let ys := Profiles.convert xs
      unless Profiles.convert ys == xs && ys.length == xs.length &&
          ys.drop 5 == payload && xs.take 4 == ys.take 4 &&
          Frame.parse ys == (Frame.parse xs).map Profiles.change do
        throw <| IO.userError "wire transformation"
      if (Frame.parse xs).isSome then ok := ok+1
      if ys != xs then changes := changes+1
    IO.println s!"{String.intercalate "-" (payload.map toString)},256,{ok},{256-ok},{changes}"

end Experiments.NKWireStudy
