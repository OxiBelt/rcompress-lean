import RCompress.Formats.Zstd.GroupSection
import RCompress.Formats.Zstd.Reverse.ChoiceGrammar

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "n,inputs,assignments,changed_end,shorter,same,longer"
  for n in [:10] do
    let mut assignments := 0
    let mut changed := 0
    let mut less := 0
    let mut tie := 0
    let mut more := 0
    for k in [:2^n] do
      let v := (List.range n).map (fun j => UInt8.ofNat (k/2^j%2))
      for ts in LZ.enumerate Group.limits [] v do
        let baseline := Group.groups 0 ts
        let reference := (Group.pack baseline).length
        for (vs,z) in Zstd.assignments Zstd.initial (asks 0 ts) do
          let path := Backward.fill ts vs
          let wire := commands 0 path
          unless wire == retag baseline vs && wire.map Sequence.offset == vs do
            throw <| IO.userError "retag"
          for mode in [WindowRule.rfc,.inclusive] do
            unless Zstd.execute (Group.ctx mode) Zstd.initial [] (Group.pool ts) n wire ==
                some (v,z) do throw <| IO.userError "replay"
          assignments := assignments+1
          if z != Group.endpoint Zstd.initial baseline then changed := changed+1
          let cost := (Group.pack wire).length
          if cost < reference then less := less+1
          else if cost == reference then tie := tie+1
          else more := more+1
    IO.println s!"{n},{2^n},{assignments},{changed},{less},{tie},{more}"
