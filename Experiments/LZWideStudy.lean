import RCompress.Formats.Shared.Search.Share.CreditDirection

namespace Experiments.LZWideStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

open Shared.Search.Share.Pricing

def run : IO Unit := do
  IO.println "words,probes,risingAtOrBelowSetup,risesAfterFirst,postingLimited"
  for w in [:33] do
    let mut probes := 0
    let mut rising := 0
    let mut later := 0
    let mut post := 0
    for t in [1:256] do
      for q in [1:65] do
        for r in [q+1,2*q,3*q+7] do
          let e := advantage w t q
          probes := probes+1
          if e ≤ w && e < advantage w t r then
            rising := rising+1
            if q > 1 then later := later+1
            if 4*t+w*q < w*t*q then post := post+1
            unless e == (w-1)*t*q && 2 ≤ w do throw <| IO.userError "term"
    IO.println s!"{w},{probes},{rising},{later},{post}"

end Experiments.LZWideStudy
