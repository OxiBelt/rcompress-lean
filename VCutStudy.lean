import RCompress.Formats.Container.VarintSchedule

open RCompress RCompress.Wire Varint.Stream Varint.Stream.Schedule Schedule.Tests

def main : IO Unit := do
  let ss := (List.range 256).map cuts
  unless ss.length == ss.eraseDups.length && (schedules 8).length == ss.length &&
      ss.all ((schedules 8).contains ·) do throw <| IO.userError "coverage"
  for s in ss do
    for v in [0:512] do
      unless verify s (BlockTest.packet v) do throw <| IO.userError "schedule"
  IO.println "workload,words,limit,groups,peak_extra,lanes,rounds,joins,levels"
  for (label,hist) in sets do
    let hit := 0 < past 1 hist && past 4 hist+past 8 hist ≤ past 1 hist &&
      2*(hist.length+past 4 hist) ≤ 3*past 1 hist
    unless better (survey hist [4,4,1]) (survey hist [1,8]) == hit do
      throw <| IO.userError "switch"
    for limit in [0,1,2,4,8] do
      let fits := ss.filter (fun s => s.all (· ≤ limit+1))
      let plans := menu hist 8 limit
      for s in fits do
        let key := survey hist s
        let wins := !fits.any (fun r => better (total hist r) key)
        unless key == total hist s && wins == plans.any (fun p => p.s == s) do
          throw <| IO.userError s!"frontier {label}, cap {limit}"
      for p in plans do
        let groups := String.intercalate "-" (p.s.map toString)
        let v := p.score
        IO.println s!"{label},{hist.length},{limit},{groups},{peak p.s},{v.lanes},{v.rounds},{v.joins},{v.depth}"
