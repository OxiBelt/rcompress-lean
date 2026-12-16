import RCompress.Formats.Zstd.Joint.HeaderResiduals

open RCompress Zstd Zstd.Joined.Stored

namespace ZResidualStudy

def word (c : Meter) (h x : Nat) :=
  (List.range (h+1)).map (fun j => c.pay (x+j) - c.pay x)

def same (c : Meter) (h x y : Nat) :=
  (c.margin x y h).value + (c.margin y x h).value == 0

end ZResidualStudy

def main : IO Unit := do
  IO.println "meter,horizon,uncapped_classes,seed_slots,distinct_seeds,moving,residual_classes"
  for (c,id) in [litMeter false,litMeter true,seqMeter].zipIdx do
    let stop := if id = 2 then 32512 else 4096
    for h in [0,1,2,8,16,31,32,64,128] do
      let raw := c.seeds stop h
      let seeds := raw.eraseDups
      let mut moving := 0
      for x in [:stop+1] do
        if c.pay x != c.pay (x+h) then
          unless seeds.contains x do throw <| IO.userError "coverage"
          moving := moving+1
      let mut kept : List Nat := []
      for x in seeds do
        if let some y := kept.find? (ZResidualStudy.same c h x) then
          unless ZResidualStudy.word c h x == ZResidualStudy.word c h y do
            throw <| IO.userError "different"
        else kept := x::kept
      let words := (seeds.map (ZResidualStudy.word c h)).eraseDups
      unless raw.length == 1+3*h && kept.length == words.length do
        throw <| IO.userError "incomplete"
      IO.println s!"{id},{h},{stop+1},{raw.length},{seeds.length},{moving},{kept.length}"
