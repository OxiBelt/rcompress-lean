import RCompress.Formats.Deflate.PatchLink
import RCompress.Formats.Gzip.Member

open RCompress Wire LZ Deflate Splice

namespace PatchStudy

def clearCheck : IO Nat := do
  let mut verified := 0
  for v in [:256] do
    let src := List.replicate 3 (UInt8.ofNat v)
    let bits := unpack src
    for i in [:24] do
      if bits[i]? == some true then
        let edited := Wire.reset src i
        unless unpack edited == bits.modify i (fun _ => false) &&
            Patch.changed src edited == [i/8] do throw <| IO.userError "flag"
        verified := verified+1
  return verified

def sample (p k : Nat) := (p+12-k)%8
def data (i : Nat) := List.replicate i (Token.lit 255)

def apply (a b : Bytes) (e : Patch.Edit) :=
  let s := a.toArray
  let head := s.extract 0 e.slot
  let rest := s.extract (e.slot+1) e.stop
  (head.push e.byte ++ rest ++ e.tail.toArray ++ b.toArray).toList

def oracle : IO Unit := do
  let count ← clearCheck
  let mut attempts := 0
  let mut one := 0
  let mut two := 0
  let mut largest := 0
  let mut short := 0
  let right := (pack (fixedBlock true [.lit 42])).modify 2 (fun x => x ||| 252)
  for k in [:8] do
    for p in [:8] do
      let j := sample p k
      let a := fixedBlock false (data k)
      let b := fixedBlock true (data j)
      let msg := List.replicate (k+j) 255 ++ [42]
      for pad in Pad.patterns p do
        let left := pack (a++b++pad)
        for blocks in [:4] do
          let keep := Pad.link 32768 0 msg.length blocks left right
          let direct := Align.link .complete 32768 0 msg.length blocks left right
          for budget in [:3] do
            attempts := attempts+1
            let out := Patch.request 32768 0 msg.length blocks budget left right
            let check := if budget == 0 then none else if budget == 1 then keep else direct
            unless out.map (apply left right) == check do throw <| IO.userError "identity"
            if let some e := out then
              let wire := e.apply left ++ right
              let edited := Patch.changed left wire
              unless inflate msg.length wire == some msg && e.slot == a.length/8 &&
                  edited.length == e.touched left.length && edited.length ≤ budget &&
                  e.slot < e.stop && e.stop ≤ left.length && left.length ≤ e.stop+1 do
                throw <| IO.userError "pieces"
              if budget == 1 then
                one := one+1
                largest := max largest e.tail.length
              else
                two := two+1
                short := max short e.tail.length
  IO.println s!"{count} bit clears, {attempts} budgets, {one} one-edit joins, {two} unrestricted joins, tails {largest} and {short}"

def read (file : String) : IO Bytes := do return (← IO.FS.readBinFile file).toList

def trial (dir : System.FilePath) (name : String) (msg a b : Bytes) : IO Unit := do
  let n := msg.length
  let some (xs,_) := rawRead .complete 32768 0 n a | throw <| IO.userError "source"
  let mark := Patch.scan 0 xs
  IO.FS.writeBinFile (dir / (name++".bin")) ⟨msg.toArray⟩
  for budget in [1,2] do
    let some e := Patch.request 32768 0 n 3 budget a b | throw <| IO.userError name
    let result := apply a b e
    let check := if budget == 1 then Pad.link 32768 0 n 3 a b else
      Align.link .complete 32768 0 n 3 a b
    let edits := Patch.indexed a.toArray result.toArray
    unless e.apply a ++ b == result && some result == check &&
        edits.length == e.touched a.length && edits.length ≤ budget &&
        (Patch.issue a.toArray mark 3 budget).map (apply a b) == check do
      throw <| IO.userError "patch"
    let shared := e.stop-1+b.length
    unless shared+e.tail.length+1 == result.length do throw <| IO.userError "account"
    IO.FS.writeBinFile (dir / (name++"-"++toString budget++".gz")) ⟨(Gzip.wrap {} msg result).toArray⟩
    IO.println s!"{name},{budget},{a.length},{b.length},{mark.last},{mark.bits},{e.slot},{e.stop},{edits.length},{e.tail.length},{shared},{result.length}"
    (← IO.getStdout).flush

def study (dir : System.FilePath) (files : List String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.println "workload,budget,left,right,flag,end,byte,stop,changed,extra,unchanged,wire"
  for (l,r) in files.zip (files.rotateLeft 1) do
    let key := (System.FilePath.mk l).fileName.getD "missing"
    trial dir key ((← read l)++(← read r)) (← read (l++".6.raw")) (← read (r++".6.raw"))
  if files.isEmpty then
    for p in [:8] do
      let n := (p+6)%8
      let left := fixedBlock true (data n)
      let msg := List.replicate n 255 ++ [42]
      let tag := [false,false,true] ++ List.replicate 4 true
      trial dir s!"dynamic{p}" msg (pack (left++tag.take (padding p))) (store [42])
    let xs := (List.range 65536).map UInt8.ofNat
    trial dir "stored" (xs++xs) (store xs) (store xs)

end PatchStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => PatchStudy.oracle
  | dir::files => PatchStudy.study dir files
  | _ => throw <| IO.userError "PatchStudy --oracle | DIR [FILE...]"
