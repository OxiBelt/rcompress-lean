import RCompress.Formats.Brotli.Reference.CompactData

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Example

def main : IO Unit := do
  let w := Example.words.expand
  IO.println "length,population,bytes,ordinary,lastOnly"
  for n in [4:32] do
    let count := population w.depths n
    let mut regular := 0
    let mut final := 0
    for i in [:count] do
      let x := w.fetch n i
      if x == hidden then regular := regular+1
      if x == special then final := final+1
      unless x == (if i == 32767 then special else hidden) do throw <| IO.userError "word"
    unless count == (if n == 4 then 32768 else 0) do throw <| IO.userError "size"
    IO.println s!"{n},{count},{n*count},{regular},{final}"
