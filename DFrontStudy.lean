import RCompress.Formats.Container.PlacedFrame

open RCompress RCompress.Container RCompress.Container.Placement.Frames

def main : IO Unit := do
  let some standard := Brotli.standard | throw <| IO.userError "RFC tables"
  IO.println "ordering_bit,padding_after,resources,prior,bytes,directory_bytes,queue_bytes,directory_offset"
  for alt in [false,true] do
    for pad in [false,true] do
      let p : Profile := ⟨if alt then .ordering else .main,pad⟩
      unless both p standard do throw <| IO.userError "two legal frames or reserved gap"
      for n in [1,2,4,8,16,24,32,64] do
        for k in [0:n+1] do
          let some (bytes,dir,peak,ptr) := row p standard n k
            | throw <| IO.userError s!"resources {n} at {k}"
          IO.println s!"{alt},{pad},{n},{k},{bytes},{dir},{peak},{ptr}"
