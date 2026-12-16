import RCompress.Formats.Deflate.Learned.DistanceHistory

open RCompress LZ Deflate Deflate.Learned Deflate.Learned.Extreme

def main : IO Unit := do
  let bytes := model.raw Extreme.path
  unless inflate source.length bytes == some source && (inflate (source.length-1) bytes).isNone do
    throw <| IO.userError "stream"
  IO.println "distance,symbol,word,extra,charge,index,position,source,stored"
  for (d,i) in distances.zipIdx do
    let j := symbol d
    let size := charge book j
    unless Learned.index (hole book) size == i do throw <| IO.userError "price"
    IO.println s!"{d},{j},{Learned.width book j},{extra j},{size},{Learned.index (hole book) size},{16513+3*i},{source.length},{bytes.length}"
