import RCompress.Formats.Zstd.Joint.FusedParseZstd

open RCompress Zstd Joined Zstd.Quotient Zstd.Seq

namespace ZDelayStudy

def test (l m count : Nat) : IO Unit := do
  let s : Summary := ⟨⟨l,m⟩,23,count⟩
  let mut tests := 0
  let mut rates := 0
  let mut extraBits := 0
  let pending := [0,1,2,3,15,16,17,19,23,31,32,47,63,64,127,255,1023,4095,65535,131071]
  for off in [1,2,3,4,5,7,8,31,63,64,127,255,511,512,32768,131074] do
    for n in [3,4,5,12,34,35,39,43,59,68,128,131,258,259,1027,8195,65539,131072] do
      let (k,f) := takeMatch s.state (s.count == 0) off n
      for p in pending do
        let (closed,g) := k.resolve p
        let standard := prepend ⟨p,off,n⟩ s
        unless closed == standard.state && f+g+s.bits == standard.bits &&
            standard.count == s.count+1 && k.more.resolve p == k.resolve (p+1) do
          throw <| IO.userError "boundary"
        tests := tests+1
        rates := rates+f
        extraBits := extraBits+g
  IO.println s!"{l},{m},{count},{tests},{rates},{extraBits}"

end ZDelayStudy

def main : IO Unit := do
  IO.println "ll_class,ml_class,tail_count,tests,early_charge,delayed_charge"
  for l in [:4] do
    for m in [:3] do
      for c in [0,1,127,128] do ZDelayStudy.test l m c
