import RCompress.Formats.Gzip.ValidationExterior

open RCompress Gzip Gzip.Subfields Gzip.Subfields.Check General

def records (n : Nat) : List Subfield :=
  (List.range n).map fun i => ⟨UInt8.ofNat (30+i),1,[]⟩

def main : IO Unit := do
  IO.println "records,layouts,low_bytes,max_charge,cold,paid_with_duplicates,paid_with_span"
  for n in [1,2,3,8,16,32,48,62,63] do
    let mut cases := 0
    let mut high := 0
    let mut cold := 0
    let mut repeated := 0
    let mut distinct := 0
    let lows := [0,1,2,3,255-4*n] |>.eraseDups
    for m in [:n] do
      for low in lows do
        let giant := Subfield.mk 81 2 (List.replicate (65280+low) 5)
        let fields := records m ++ giant :: records (n-1-m)
        let data := bytes fields
        let pos := 4*m
        let (answer,probes) := (baseline data.length).run data
        unless answer && data.length < 65536 && probes.length == 3*n &&
            General.charge pos giant.data.length probes == 0 do
          throw <| IO.userError "exterior"
        let all := [List.replicate 765 (pos+5),List.range' (pos+5) 765]
        for extra in all do
          let trace := extra++probes
          let observed := General.charge pos giant.data.length trace
          unless observed == 765 && General.outside pos giant.data.length trace == probes &&
              observed+3*n == trace.length do throw <| IO.userError "counting"
        high := max high (3*n+765)
        cases := cases+1
        cold := cold+probes.length
        repeated := repeated+765+probes.length
        distinct := distinct+765+probes.length
    IO.println s!"{n},{cases},{lows.length},{high},{cold},{repeated},{distinct}"
