import RCompress.Formats.Shared.Search.Share.ActivationInterval

namespace Experiments.LZTurnStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

open Shared.Search.Share.Pricing

def run : IO Unit := do
  IO.println "words,ranks,first,last,active,reentry,final"
  for w in [1,2,3,4,7,8,16,32,64,128,255,256,32768] do
    for t in [1,2,3,4,7,8,16,32,63,64,127,128,255] do
      let mut low := 1025
      let mut high := 0
      let mut count := 0
      let mut phase := 0
      for q in [:1025] do
        let active := decide (openAt w t q)
        let expected := decide (w+t*q < w*t*q ∧ w+t*q < 4*t+w*q)
        unless active == expected do throw <| IO.userError "threshold"
        if active then
          if phase == 2 then throw <| IO.userError "return"
          phase := 1
          count := count+1
          low := min low q
          high := max high q
        else if phase == 1 then phase := 2
      unless (t > w || phase != 2) && (count == 0 || count == high-low+1) do
        throw <| IO.userError "interval"
      IO.println s!"{w},{t},{low},{high},{count},false,{phase}"

end Experiments.LZTurnStudy
