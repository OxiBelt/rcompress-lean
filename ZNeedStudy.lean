import RCompress.Formats.Zstd.NeedTransfer
import RCompress.Formats.Zstd.NeedSweep

open RCompress Zstd

namespace ZNeedStudy

def sequences : List (List Sequence) :=
  let steps := (List.range 2).flatMap fun l =>
    (List.range 9).map fun o => Sequence.mk l o 3
  [[]] ++ steps.map (fun q => [q]) ++
    steps.flatMap (fun q => steps.map fun t => [q,t]) ++
    [[⟨1,4,2⟩],[⟨0,8,131075⟩],[⟨131072,4,3⟩],[⟨0,3,5⟩,⟨0,1,7⟩,⟨2,1,4⟩]]

def check (r : Repeats) : IO Unit := do
  let mut probes := 0
  let mut impossible := 0
  let mut same := 0
  let mut rfcAbove := 0
  let mut inclusiveAbove := 0
  let mut trials := 0
  let mut success := 0
  let mut truncated := 0
  let mut changed := 0
  for n in [:4] do
    let h := (List.range n).map fun i => (10+i).toUInt8
    for m in [:4] do
      let pool := (List.range m).map fun i => (40+i).toUInt8
      for qs in sequences do
        probes := probes+1
        let scan := Footprint.scan n r m qs
        if let some a := scan then
          if a.need.rfc > a.need.inclusive then rfcAbove := rfcAbove+1
          else if a.need.inclusive > a.need.rfc then inclusiveAbove := inclusiveAbove+1
          else same := same+1
        else impossible := impossible+1
        for d in [0,1,3,4,8] do
          let seed := (List.range d).map fun i => (100+i).toUInt8
          for rule in [WindowRule.rfc,.inclusive] do
            for w in [:10] do
              let c : Context := ⟨w,seed,rule⟩
              for k in [5,32] do
                trials := trials+1
                let replay := execute c r h pool k qs
                let predicted := scan.any fun a => decide (a.need.fits c) && a.count ≤ k
                unless predicted == replay.isSome do
                  throw <| IO.userError s!"admission {repr (c,r,h,pool,k,qs)}"
                if let some (out,s) := replay then
                  success := success+1
                  let some a := scan | throw <| IO.userError "missing footprint"
                  unless a.count == out.length && a.last == s do
                    throw <| IO.userError "summary"
                  if a.need.seed < d then
                    truncated := truncated+1
                    let shorter := { c with dictionary := LZ.retain a.need.seed seed }
                    unless execute shorter r h pool k qs == replay do
                      throw <| IO.userError "wrong suffix"
                  if a.need.seed > 0 then
                    let alt := { c with dictionary := seed.set (d-a.need.seed) 255 }
                    let some (out',_) := execute alt r h pool k qs
                      | throw <| IO.userError "rejected different seed"
                    if out != out' then changed := changed+1
                    else throw <| IO.userError "unobserved deepest byte"
  IO.println s!"{r.first},{r.second},{r.third},{probes},{impossible},{same},{rfcAbove},{inclusiveAbove},{trials},{success},{truncated},{changed}"

end ZNeedStudy

def main : IO Unit := do
  IO.println "rep1,rep2,rep3,probes,impossible,same,higherRFC,higherInclusive,queries,accepted,shorter,observed"
  for r in [Zstd.initial,⟨3,1,3⟩,⟨2,2,1⟩,⟨0,1,0⟩] do
    ZNeedStudy.check r
