import RCompress.Formats.Container.FrameFeed

open RCompress RCompress.Container RCompress.Container.Stream.FrameTest

def main : IO Unit := do
  IO.println "family,strings,parsed,blocked,packet_lists"
  for (label,words) in variants do
    let mut parsed := 0
    let mut splits := 0
    for xs in words do
      if (Frame.parse xs).isSome then parsed := parsed+1
      unless check xs (xs.map (fun b => [b])) 16 8 do throw <| IO.userError "bytewise"
      splits := splits+1
      for i in [0:xs.length+1] do
        let triple := [xs.take i,[],xs.drop i]
        unless check xs triple (i%128) (i%13) do throw <| IO.userError "consumer"
        splits := splits+1
    IO.println s!"{label},{words.length},{parsed},{words.length-parsed},{splits}"
