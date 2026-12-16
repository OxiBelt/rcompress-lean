import RCompress.Formats.Deflate.Learned.LearnedPriceDip
import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.SkylineSolver

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned
def main : IO Unit := do
  let h : Bytes := [0,0,0,0]
  IO.println "book,cap,width,fast,queries,points,blocks,changed"
  for (b,id) in [Learned.dense,Extreme.model,Skyline.Unsaturated.studyBook,
      Skyline.FarChoice.studyBook,trained [.lit 0,.copy 1 3]].zipIdx do
    for w in [2,4,8] do
      for cap in [2*w-3,2*w-2,16] do
        let mut total := 0
        let mut blocks := 0
        let mut diff := 0
        for v in [[],[0,0,0,0],[0,0,0,0,0,1,0],[1,1,1,1,1,0,1],h++h] do
          let r := JointFixed.Request.full h v 4 w cap
          let sol := Skyline.Schedule.solve b r .tree
          let ref := baseline b r
          unless sol == Skyline.Schedule.solve b r .scalar && sol.length == ref.length &&
              (ref.map Solution.price).all (sol.map Solution.price).contains do
            throw <| IO.userError "solver"
          total := total+sol.length
          blocks := blocks+(project sol).length
          if sol != ref then diff := diff+1
          for x in sol do
            unless readStream .complete 32768 h v.length (b.raw x.tokens++[17,44]) ==
              some (v,[17,44]) do throw <| IO.userError "suffix"
        IO.println s!"{id},{cap},{w},{decide (2*w-2 ≤ cap)},5,{total},{blocks},{diff}"
