import RCompress.Algorithms.Waves.RelativeIndex

open RCompress RCompress.LZ.Wave.Local

def main : IO Unit := do
  IO.println "slots,writes,lookups,full_overwrites,final_cursor"
  for w in [0,1,2,3,4,6,13,14,23,29,30,47,55,59,61,62,127,256] do
    let mut buf := Recent.init w 0
    let mut checks := 0
    let mut over := 0
    let total := 4*w+13
    for t in [:total] do
      for d in [1:min w t+1] do
        unless buf.read 0 d == t+1-d do throw <| IO.userError "index"
        checks := checks+1
      if 0 < w && w ≤ t then
        unless buf.slots[buf.cursor]? == some (t+1-w) do throw <| IO.userError "last"
        over := over+1
      buf := buf.push (t+1)
      unless buf.slots.size == w && buf.cursor < max 1 w do throw <| IO.userError "shape"
    IO.println s!"{w},{total},{checks},{over},{buf.cursor}"
