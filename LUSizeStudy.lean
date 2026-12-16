import RCompress.Formats.Brotli.Reference.AddressCeiling

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "prefix,lists,population,transforms,limit,extended,charge"
  for pre in [0,16777200,2^31-16,2^62-16] do
    for lists in [1,8,16,32,63,64] do
      for bits in [1,10,15] do
        for recipes in [1,121,255] do
          let d := pre+lists*(2^bits)*recipes
          let q := Singleton.choose d
          let p := params q.window.large q.config
          unless d ≤ addressMax && d ≤ wideMax && q.price ≤ 82 &&
              p.resolve {} q.index.code q.index.extra == d do throw <| IO.userError "address"
          IO.println s!"{pre},{lists},{2^bits},{recipes},{d},{q.window.large},{q.price}"
