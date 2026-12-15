import RCompress.Algorithms.Waves.ProbeTrace

open RCompress LZ LZ.Wave Rebase

namespace WTraceStudy

def test (id r : Nat) (ts : List Token) : IO Unit := do
  let menu := Profile.menu r
  let f : Fee := fun m => 4+3*m.stages
  let h := (List.range 32).map UInt8.ofNat
  let some out := decode ⟨512,1,258⟩ h ts | throw <| IO.userError "source"
  let literals := ts.countP fun t => match t with
    | .lit _ => true
    | .copy .. => false
  let mut jobs := 0
  let mut runs := 0
  let mut total := 0
  let mut low := 0
  let mut high := 0
  let mut gain := 0
  let mut loss := 0
  for b in [5,8,10,13,16,22,27,32,38,45,56,69,92,118,166,200,411,800] do
    let cs := Folded.log ts menu f b 256
    let n := Folded.commands ts menu f b 256
    let result := Folded.query ts menu f b 256
    let bytes := cs.length*out.length
    unless cs.length == cs.eraseDups.length && cs.length == result.2 &&
        cs.length*ts.length ≤ n && n ≤ bytes do throw <| IO.userError "trace"
    let mut actual := 0
    for c in cs do
      for t in ts do
        match t with
        | .lit _ => actual := actual+1
        | .copy d k =>
          let rs := Shortcut.Bands.bands c d k
          actual := actual+rs.length
    if n != actual then throw <| IO.userError "accounting"
    let shared := cs.length*literals
    if 3*(n-shared) < bytes-shared then gain := gain+1
    if bytes-shared < 3*(n-shared) then loss := loss+1
    if jobs == 0 then low := n
    low := min low n
    high := max high n
    runs := runs+n
    total := total+bytes
    jobs := jobs+cs.length
  IO.println s!"{id},{2^r},{jobs},{total},{runs},{low},{high},{gain},{loss},{jobs*literals}"

end WTraceStudy

def main : IO Unit := do
  IO.println "case,width,probes,positions,commands,least,most,wins_at_3,losses_at_3,literal_positions"
  let data : List (List Token) := [[.lit 1],[.copy 1 4],[.copy 1 32],[.copy 1 128],
    [.copy 3 50,.lit 7,.copy 7 30],[.copy 13 50,.copy 20 80],
    List.replicate 20 (.copy 1 3),(List.range 64).map (fun n => Token.lit (UInt8.ofNat n))]
  for (ts,id) in data.zipIdx do
    for r in [1:7] do WTraceStudy.test id r ts
