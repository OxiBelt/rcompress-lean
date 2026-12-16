import RCompress.Formats.Zstd.Templates.Schedule.ActiveOrigins
import RCompress.Formats.Zstd.Templates.Schedule.Robust.ReverseMarks

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "length,logs,marks,unmoved,restored"
  for n in [:12] do
    let mut total := 0
    let mut fixed := 0
    for mask in [:2^n] do
      let keys := (List.range n).reverse.filter (fun i => mask.testBit i)
      let ms := keys.map (fun i => Mark.mk i (asOrigin (i+7)))
      let turned := mirror n ms
      let chronological := (turned.map Mark.remaining).reverse
      unless mirror n turned == ms && chronological == chronological.mergeSort &&
         turned.length == ms.length do throw <| IO.userError "mirror"
      total := total+ms.length
      if turned == ms then fixed := fixed+1
    IO.println s!"{n},{2^n},{total},{fixed},{2^n}"
