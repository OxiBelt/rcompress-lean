import RCompress.Formats.Container.RowSeries

open RCompress RCompress.Container RCompress.Container.Stream Wire

namespace QSeriesStudy

def trial (n : Nat) : IO Unit := do
  let rows := (List.range n).map fun j =>
    Entry.mk (127+j*13) (List.replicate (j%9) (UInt8.ofNat (7*j)))
  let raw := rows.flatMap Entry.put
  let mut trials := 0
  let mut cuts := 0
  let mut accepted := 0
  let mut finished := 0
  for k in [0,1,n/2,n,n+1].eraseDups do
    let extra := if k > n then [Entry.mk 128 []] else []
    let prior := rows.take k ++ extra
    let q := Match.start prior
    let variants := [raw,raw.dropLast,raw++[128],raw++[0,0],raw.modify 0 (· ^^^ 1),
      raw.modify (raw.length/2) (· ^^^ 128),List.replicate 9 128]
    for xs in variants do
      let reference := (ByteGrammar.series Entry.parser xs).bind (fun es => es.foldlM Match.push q)
      let one := Match.feed q (xs.map (fun b => [b]))
      unless one == reference do throw <| IO.userError "bytes"
      if one.isSome then accepted := accepted+1
      if (one.bind Match.close).isSome then finished := finished+1
      let indices := if n ≤ 16 then List.range (xs.length+1)
        else [0,1,2,xs.length/2,xs.length-1,xs.length]
      for i in indices do
        unless Match.feed q [xs.take i,[],xs.drop i] == reference do
          throw <| IO.userError "packet"
        cuts := cuts+1
      trials := trials+1
  IO.println s!"{n},{raw.length},{trials},{accepted},{finished},{cuts}"

end QSeriesStudy

def main : IO Unit := do
  IO.println "rows,bytes,streams,matched_prefix,matched_all,splits"
  for n in [0,1,2,3,4,8,16,32,64,128,512] do QSeriesStudy.trial n
