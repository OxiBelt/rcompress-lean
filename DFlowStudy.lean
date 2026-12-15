import RCompress.Formats.Container.DirectorySweep

open RCompress.Container.Activation RCompress.Container.Activation.Examples

def main : IO Unit := do
  IO.println "base,events,vectors,multiple_roots,unsafe_unsorted,total_probes,full_sweeps"
  for b in [1,12,123,125,126,127,128,16381,16383] do
    for n in [0:6] do
      let mut count := 0
      let mut multi := 0
      let mut unsafeOrder := 0
      let mut reads := 0
      let mut full := 0
      for xs in ladders b n do
        let answer := solve frame b xs
        let all := roots b xs
        let calls := probes frame b (arrange xs)
        unless all.head? == some answer && calls == min xs.length (active xs answer+1) do
          throw <| IO.userError "minimum or probe count"
        if all.length > 1 then multi := multi+1
        if sweep frame b xs != answer then unsafeOrder := unsafeOrder+1
        if calls == xs.length then full := full+1
        count := count+1
        reads := reads+calls
      IO.println s!"{b},{n},{count},{multi},{unsafeOrder},{reads},{full}"
