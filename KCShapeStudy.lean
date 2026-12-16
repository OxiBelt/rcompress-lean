import RCompress.Formats.Deflate.Coupled.SingleSegment

open RCompress Deflate Deflate.Dynamic Deflate.Coupled.Band

def expand (prev : Option Nat) (xs : List Dynamic.Run) : List Nat :=
  match xs with
  | [] => []
  | r::rs =>
    let w := r.value prev
    List.replicate r.count w ++ expand (some w) rs

def main : IO Unit := do
  let extras : List Dynamic.Run :=
    [⟨0,0⟩,⟨16,0⟩,⟨16,3⟩,⟨17,0⟩,⟨17,7⟩,⟨18,0⟩,⟨18,127⟩]
  IO.println "seed_position,scripts,max_length,max_active,all_contiguous"
  for pos in [:5] do
    let mut runs := 0
    let mut longest := 0
    let mut most := 0
    for a in extras do
      for b in extras do
        for c in extras do
          for d in extras do
            let rs := [a,b,c,d].insertIdx pos ⟨4,0⟩
            if rs.head?.map (·.symbol) == some 16 then continue
            let xs := expand none rs
            let active := xs.count 4
            let i := xs.idxOf 4
            unless xs == List.replicate i 0 ++ List.replicate active 4 ++
                List.replicate (xs.length-i-active) 0 do throw <| IO.userError "shape"
            runs := runs+1
            longest := max longest xs.length
            most := max most active
    IO.println s!"{pos},{runs},{longest},{most},true"
