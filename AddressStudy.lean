import RCompress.Experiments.AddressExample

open RCompress Brotli Resize
namespace AddressStudy

def sample : List Site := (List.range 6).flatMap fun p =>
  (List.range 7).map fun i => ⟨p,i+1⟩

def traces : List (List Site) :=
  [[]] ++ sample.map (fun s => [s]) ++ sample.flatMap (fun s => sample.map fun x => [s,x])

def same (a b lz : Nat) (xs : List Site) :=
  xs.all fun s => decide (address lz a s = address lz b s)

def grid (std : Standard) : IO Unit := do
  let mut tests := 0
  let mut locked := 0
  for lz in [0,1,3,7] do
    let src := { ordinary std with lz := ((List.range lz).map fun i => (i+17).toUInt8).toArray }
    for xs in traces do
      let limit := measure 0 xs
      for a in [:8] do
        let oracle := (List.range 8).filter fun b => same a b lz xs
        if oracle.length == 1 then locked := locked+1
        unless oracle.head? == some (min a limit) do throw <| IO.userError "minimum"
        for b in [:8] do
          tests := tests+1
          unless oracle.contains b == decide (min a limit = min b limit) do
            throw <| IO.userError "agreement"
    let mut casesChecked := 0
    let mut stable := 0
    let mut divergent := 0
    let mut accidental := 0
    for s in sample do
      let h : History := { bytes := ((List.range s.position).map Nat.toUInt8).toArray }
      for a in [:8] do
        let env : Environment := ⟨std.context,src,a,false⟩
        for b in [:8] do
          for len in [2,4,7] do
            let ref : Reference := ⟨5,s.distance,len,0⟩
            let original := copy env h ref 32
            let adjusted := copy (resize env b) h ref 32
            casesChecked := casesChecked+1
            if same a b lz [s] then
              stable := stable+1
              unless original == adjusted do throw <| IO.userError "unexpected copy"
            else if original != adjusted then divergent := divergent+1
            else if original.isSome then accidental := accidental+1
    IO.println s!"{lz},{casesChecked},{stable},{divergent},{accidental}"
  IO.println s!"{tests} address decisions, {locked} unique-window rows"

def bands (large : Bool) : IO Unit := do
  let levels := (List.range (if large then 53 else 15)).map fun i => Window.mk (i+10) large
  let mut attempts := 0
  for old in levels do
    for point in levels do
      for d in [point.size-1,point.size,point.size+1] do
        let trace := [Site.mk (old.size+1) d]
        let observed := levels.filter fun next => same old.size next.size 7 trace
        unless observed.head? == some (lower old (measure 0 trace)) do
          throw <| IO.userError "rounding"
        attempts := attempts+levels.length
  IO.println s!"{large},{levels.length},{attempts}"

end AddressStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "standard"
  IO.println "prefix,copies,stable,changed,equal_with_new_address"
  AddressStudy.grid std
  IO.println "large,levels,queries"
  AddressStudy.bands false
  AddressStudy.bands true
