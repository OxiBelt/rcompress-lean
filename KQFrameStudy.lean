import RCompress.Formats.Zstd.Templates.Schedule.PlannedFrame

open RCompress Zstd Huffman Templates Templates.Schedule

def main : IO Unit := do
  IO.println "blocks,input,wire,predicted,log,tableWrites"
  for count in [1,2,4,8,12,16,23] do
    for n in [0,3,29,38,39,137,1024] do
      let chunks := (List.range count).map fun i =>
        (List.range n).map fun j => UInt8.ofNat (15*(i/2%10)+j%12)
      let xs := chunks.flatten
      let wire := frame chunks
      for rule in [WindowRule.rfc,.inclusive] do
        for cap in [xs.length-1,xs.length,xs.length+1] do
          let out := readSeriesFast (Group.profile rule) cap wire
          let want := if xs.length ≤ cap then some xs else none
          unless out == want do throw <| IO.userError "budget"
      let want := 6+predicted chunks
      unless wire.length == want && want ≤ 6+xs.length+3*count do throw <| IO.userError "bound"
      IO.println s!"{count},{xs.length},{wire.length},{want},{(log chunks).length},{touches (jobs chunks)}"
