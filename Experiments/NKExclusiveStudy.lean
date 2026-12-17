import RCompress.Formats.Container.Profiles.OneConvention

namespace Experiments.NKExclusiveStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "tail,flags,onlyMain,onlyOrdering,both,neither"
  let data : Bytes := [3,2,0,0]
  let ender : Bytes := [3,10,0,0]
  let tails : List (String × Bytes) := [("empty",[]),("data",data),
    ("two",data++data),("footer",data++ender),("directoryless",data++data++ender),
    ("padding",data++ender++[0]),("double",data++ender++ender),("syntax",[2,77,99])]
  for (name,tail) in tails do
    let mut mainOnly := 0
    let mut inverseOnly := 0
    let mut neither := 0
    for i in [0:256] do
      let xs := Frame.signature ++ i.toUInt8::tail
      let test := fun c => [false,true].any fun pad => (Container.inspect ⟨c,pad⟩ xs).isSome
      let m := test .main
      let o := test .ordering
      if m && o then throw <| IO.userError "overlap"
      if m then mainOnly := mainOnly+1
      else if o then inverseOnly := inverseOnly+1
      else neither := neither+1
    IO.println s!"{name},256,{mainOnly},{inverseOnly},0,{neither}"

end Experiments.NKExclusiveStudy
