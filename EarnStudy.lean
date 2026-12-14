import RCompress.Cost.EarnCover
import RCompress.Algorithms.EarnIndex
import RCompress.Cost.EarnObserve

open RCompress Wire Deflate Splice

namespace EarnStudy

def check (bs : Bytes) (mark : Patch.Mark) (cap : Nat) : IO Nat := do
  let a := bs.toArray
  let i := EditBudget.inspect a mark cap
  let rate := EditBudget.saved i
  let minEdits := EditBudget.debit i
  let one := Patch.issue a mark cap 1
  let some best := Patch.issue a mark cap 2 | throw <| IO.userError "expected two"
  let leader := one.getD best
  unless leader.touched bs.length == minEdits &&
      (leader.apply bs).length == (best.apply bs).length+rate &&
      (rate == 0 || best.touched bs.length == 2) &&
      (minEdits == 1) == one.isSome do throw <| IO.userError "labels"
  let k := mark.bits%8
  let code := EditBudget.highBits a mark.bits
  let low := (Pad.pick k cap (low (padding k) code)).isSome
  unless low == one.isSome do throw <| IO.userError "phase"
  return i

def scan : IO Unit := do
  IO.println "cap,blocked,save9,save8,save7,save4,save2,save1,save0"
  for cap in [1,2,3,4,1000] do
    let mut row := Array.replicate 8 0
    for p in [:8] do
      let n := (p+6)%8
      let first := fixedBlock true (List.replicate n (.lit 255))
      for pad in Pad.patterns p do
        let bs := pack (first++pad)
        let some (ps,_) := rawRead .complete 32768 0 n bs |
          throw <| IO.userError "source"
        let i ← check bs (Patch.scan 0 ps) cap
        row := row.modify i (·+1)
    let line := String.intercalate "," (row.toList.map toString)
    IO.println s!"{cap},{line}"

def report (path : String) : IO Unit := do
  let n := (← IO.FS.readBinFile path).size
  for level in [1,6,9] do
    let source := (← IO.FS.readBinFile s!"{path}.{level}.raw").toList
    let some (ps,_) := rawRead .complete 32768 0 n source | throw <| IO.userError path
    let mark := Patch.scan 0 ps
    let code ← check source mark 3
    let name := (System.FilePath.mk path).fileName.getD "missing"
    IO.println s!"{name},{level},{source.length},{mark.bits%8},{EditBudget.highBits source.toArray mark.bits},{code},{EditBudget.debit code},{EditBudget.saved code}"

end EarnStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then EarnStudy.scan else
    IO.println "workload,level,input,phase,padding,report,required,benefit"
    for f in args do EarnStudy.report f
