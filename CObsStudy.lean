import RCompress.Formats.Gzip.HeaderQuotient

open RCompress Gzip.Resume.Language

namespace CObsStudy

def test (n : Nat) : IO Unit := do
  let mut changed := 0
  let mut same := 0
  let mut tests := 0
  for i in [:256] do
    let w := BitVec.ofNat 32 (2654435761*i+17)
    let k := code n w
    let fake := sampleState n k
    let next := UInt8.ofNat i
    unless code n fake == k && code n w == k &&
        consumeByte (n+1) (code (n+1) w) next == code n (CRC.step w next) do
      throw <| IO.userError "one"
    if fake != w then changed := changed+1
    let data := List.replicate (min n (i%37)) next
    let d := consumeBytes n k data
    let tail := n-data.length
    unless d == code tail (CRC.run w data) && d == code tail (CRC.run fake data) do
      throw <| IO.userError "chunk"
    if i < 4 then
      let suffix := List.replicate tail 15
      let a := CRC.run w (data++suffix)
      let b := CRC.run fake (data++suffix)
      unless CRC.Header.field a == CRC.Header.field b do throw <| IO.userError "tag"
      if CRC.Header.field (CRC.run a [1,2]) == CRC.Header.field (CRC.run b [1,2]) then
        same := same+1
      tests := tests+1
  IO.println s!"{n},{CRC.levels n},256,{changed},{tests},{same}"

end CObsStudy

def main : IO Unit := do
  IO.println "bytes_left,levels,samples,changed_states,tag_checks,agree_two_later"
  for n in [0,1,2,3,7,15,16,63,255,256,257,1024,32768,65535] do CObsStudy.test n
