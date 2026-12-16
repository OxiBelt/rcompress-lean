import RCompress.Formats.Zstd.Joint.PriceFactors

open RCompress Zstd Zstd.Joined Stored Compact Box

namespace ZFactorsStudy

def exampleKeys (i : Nat) : List Position :=
  [⟨i,.raw,classify false i 0 0⟩,⟨i,.pending 0 0 0 true,classify false i 31 1⟩,
    ⟨i,.pending 1 2 15 false,classify true i 4095 127⟩,
    ⟨i,.pending 3 0 32 false,classify false i 32 128⟩,
    ⟨i,.pending 1 1 65535 false,classify true i 65535 132⟩,
    ⟨i,.pending 2 2 0 false,classify true i 4096 32511⟩]

def check (f : Nat → Int) (p : Peak) (n : Nat) : Bool :=
  p.pos ≤ n && p.value == f p.pos && (List.range (n+1)).all fun i => decide (f i ≤ p.value)

end ZFactorsStudy

def main : IO Unit := do
  IO.println "horizon,pairs,box_slots,separate_slots,actual_probes,peak_probes"
  for i in [0,1,3,16,64,128,1024,4096] do
    let u := litKind true
    let s := Kind.sequences
    let cases := ZFactorsStudy.exampleKeys i
    let mut total := 0
    let mut high := 0
    for x in cases do
      for y in cases do
        let l := tariffPeak u x.key.lit y.key.lit i
        let c := tariffPeak s x.key.seq y.key.seq (i/3)
        let p := pricePeak x.late y.late i
        unless ZFactorsStudy.check (adjustment u x.key.lit y.key.lit) l i &&
            ZFactorsStudy.check (adjustment s x.key.seq y.key.seq) c (i/3) &&
            ZFactorsStudy.check (excess x.late y.late) p i do throw <| IO.userError "peak"
        let n := (u.meter.trials (u.witness x.key.lit) i).length +
          (s.meter.trials (s.witness x.key.seq) (i/3)).length +
          (Pending.Merge.scan i x.late y.late).length
        total := total+n
        high := max high n
    let pairs := cases.length^2
    IO.println s!"{i},{pairs},{pairs*(i+1)^2*(i/3+1)},{pairs*(2*i+i/3+3)},{total},{high}"
