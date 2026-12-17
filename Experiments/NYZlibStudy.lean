import RCompress.Algorithms.Reservation.GrowthZlib

namespace Experiments.NYZlibStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "cinfo,window,headers,attempts,accepted,outsideWindow,missing,wrongPrefix,damagedTrailer"
  for i in [0:8] do
    let w := 2^(8+i)
    let dict := (List.range (w+1)).map fun j => UInt8.ofNat (j*139+1)
    let mut headers := 0
    let mut attempts := 0
    let mut good := 0
    let mut outside := 0
    let mut missing := 0
    let mut wrong := 0
    let mut damaged := 0
    for level in [0:4] do
      for check in [0:32] do
        let header : Zlib.Header := ⟨i,level,true,check⟩
        if (256*header.cmf+header.flags)%31 != 0 then continue
        headers := headers+1
        for d in [w,w+1] do
          if d > 32768 then continue
          let answer := scalar dict d 3
          let wire := header.bytes ++ Zlib.dictID (some dict) ++
            Deflate.serializeFixed [.copy d 3] ++ Wire.big 4 (Adler.checksum answer)
          for policy in [Strategy.terminal,.minimax,.powers] do
            let expected := if d ≤ w then some answer else none
            let read := Wrapped.decode policy 1 8
            unless read (some dict) 3 wire == expected && Zlib.decode (some dict) 3 wire == expected do
              throw <| IO.userError "window"
            attempts := attempts+1
            if d > w then
              outside := outside+1
              continue
            good := good+1
            unless (read none 3 wire).isNone do throw <| IO.userError "missing"
            missing := missing+1
            unless (read (some (dict.set 0 2)) 3 wire).isNone do throw <| IO.userError "prefix"
            wrong := wrong+1
            let changed := wire.set (wire.length-1) (wire.getLast! ^^^ 1)
            unless (read (some dict) 3 changed).isNone do throw <| IO.userError "checksum"
            damaged := damaged+1
    IO.println s!"{i},{w},{headers},{attempts},{good},{outside},{missing},{wrong},{damaged}"

end Experiments.NYZlibStudy
