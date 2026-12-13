import RCompress.Formats.Zlib.ZlibCopy

open RCompress Adler Zlib.Symbolic

namespace AdlerStudy

def data (n salt : Nat) := (List.range n).map fun i =>
  UInt8.ofNat (i*11 + (i*i)/7 + salt*19 + (salt*i)/13)

def expand (h : Bytes) (d n : Nat) : Bytes := Id.run do
  let mut a := h.toArray
  for _ in [:n] do a := a.push a[a.size-d]!
  return a.toList

def vectors (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  IO.println "history,distance,copy,preset,bytes,message_adler"
  for (m,d,n) in [(1,1,3),(2,1,258),(2,2,255),(19,5,5),(37,31,47),(258,258,257),
      (258,257,258),(32768,32768,257),(65535,32768,258),(65536,32768,258),
      (98017,19,201)] do
    let h := data m d
    let all := expand h d n
    for pre in [false,true] do
      let got := encode pre h d n
      if !pre && m > 65535 then
        unless got.isNone do throw <| IO.userError "stored-block limit"
        continue
      let some wire := got | throw <| IO.userError "zlib"
      let xs := if pre then all.drop m else all
      let key := if pre then some h else none
      let k := xs.length
      unless wire.length == (if pre then 10 else 11+m)+bytes d n &&
          Zlib.decode key k wire == some xs && Zlib.decode key (k-1) wire == none &&
          Zlib.decode key k (wire.modify (wire.length-1) (· ^^^ 1)) == none do
        throw <| IO.userError "wrong message"
      if pre then
        unless Zlib.decode none k wire == none &&
            Zlib.decode (some (h.modify 0 (· ^^^ 1))) k wire == none do
          throw <| IO.userError "missing or changed dictionary"
      let name := s!"{m}-{d}-{n}-{pre}"
      IO.FS.writeBinFile (dir / (name++".zz")) ⟨wire.toArray⟩
      IO.FS.writeBinFile (dir / (name++".bin")) ⟨xs.toArray⟩
      if pre then IO.FS.writeBinFile (dir / (name++".dict")) ⟨h.toArray⟩
      IO.println s!"{m},{d},{n},{pre},{wire.length},{Adler.digest xs}"
  for (d,n) in [(0,3),(1,0),(2,2),(3,259),(32769,4)] do
    unless (encode true (data 32769 d) d n).isNone do throw <| IO.userError "guard"

def cuts : IO Unit := do
  let mut count := 0
  for d in [1:259] do
    let h := data (d+300) d
    let seed := h.drop 300
    let p := run start (h.take 300)
    let s := run p seed
    let mut buf := h.toArray
    let mut cumulative := s
    let mut separate := start
    for n in [:261] do
      let y := run p (seed.take (n%d))
      for answer in [directly d n p s y,quick false d n p s y,quick true d n p s y] do
        unless answer == cumulative && reset s answer n == separate do
          throw <| IO.userError s!"cut {d} {n}"
      count := count+1
      let x := buf[buf.size-d]!
      buf := buf.push x
      cumulative := step cumulative x
      separate := step separate x
  for d in [1,3,7,32768] do
    let h := data (d+11) 17
    for n in [259,1024,65521,131072] do
      let xs := expand h d n
      let (s,z) := collect h d n
      unless z == run start xs && reset s z n == run start (xs.drop h.length) do
        throw <| IO.userError "long"
  let mut folded := 0
  for low in [:65536] do
    for high in [0,1,1023,1024,32768,65534,65535] do
      let x := high*65536+low
      for twice in [false,true] do
        if !twice && high > 1023 then continue
        unless endWord twice (UInt32.ofNat x) == x%modulus do throw <| IO.userError "fold"
        folded := folded+1
  IO.println s!"{count} prefix cuts, 16 extended copies, {folded} reductions"

end AdlerStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => AdlerStudy.cuts
  | ["--vectors",dir] => AdlerStudy.vectors dir
  | _ => throw <| IO.userError "AdlerStudy --oracle | --vectors DIR"
