import RCompress.Formats.Zstd.Templates.Schedule.ScheduleVectors
import RCompress.Formats.Zstd.Templates.Schedule.RenderSegments

open RCompress Zstd Templates Templates.Schedule

def main : IO Unit := do
  let rows := [spike 240,[],[0,255],spike 240,spike 0,spike 5,spike 5,[0],spike 120,spike 240]
  IO.println "cut,blocks,firstMarks,lastMarks,bytes,lastFlags"
  for cut in [:rows.length+1] do
    let a := rows.take cut
    let b := rows.drop cut
    let left := decisionAt none (jobs a)
    let old := exitState none left
    let right := decisionAt old (jobs b)
    let localBlocks := segment b.isEmpty none left a.length a ++ render old right b.length b
    let marks := translate b.length left ++ right
    let globalBlocks := render none marks rows.length rows
    unless Group.body localBlocks == Group.body globalBlocks &&
        readSeriesFast (Group.profile .rfc) rows.flatten.length (wrap localBlocks) == some rows.flatten do
      throw <| IO.userError "stitch"
    let size := (Group.body localBlocks).length
    IO.println s!"{cut},{rows.length},{left.length},{right.length},{size},{(localBlocks.filter Block.last).length}"
