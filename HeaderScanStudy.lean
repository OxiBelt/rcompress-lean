import RCompress.StudyBase
open RCompress Wire Gzip

structure Score where
  layout : String
  chunk : Nat
  calls : Nat
  ahead : Nat
  observed : Nat
  capacity : Nat

def Score.better (x y : Score) : Bool :=
  let a := [x.calls,x.ahead,x.capacity]
  let b := [y.calls,y.ahead,y.capacity]
  a != b && (a.zip b).all (fun (i,j) => i ≤ j)

def runScan {σ : Type} (p : Scanner σ Unit) (code : Numbering σ) (layout : String)
    (capacity chunk : Nat) (xs : Array UInt8) (h : Nat) : IO Score := do
  let mut g := Scanner.freeze code p.start
  let mut high := 0
  for j in [:(xs.size+chunk-1)/chunk] do
    let part := xs.extract (j*chunk) ((j+1)*chunk)
    let (next,suffix) := p.packed code g part.toList
    match next with
    | .reject => throw <| IO.userError "header"
    | .accept () =>
      let seen := j*chunk + part.size
      unless h + suffix.length == seen && suffix.toArray == xs.extract h seen do
        throw <| IO.userError "header cursor"
      return ⟨layout,chunk,j+1,suffix.length,high,capacity⟩
    | .need i =>
      unless suffix.isEmpty && i < code.count && (j+1)*chunk < h do
        throw <| IO.userError "header progress"
      high := max high (if i == 0 then 0 else i.log2+1)
      g := next
  throw <| IO.userError "missing header completion"

def main (args : List String) : IO Unit := do
  IO.println "flags,case,header_bytes,crc_bytes,layout,chunk,calls,ahead,peak_saved_bits,fixed_bits,frontier"
  for i in [:32] do
    if !args.isEmpty && !args.contains (toString i) then continue
    for large in [false,true] do
      let h := Experiments.OptionalHeaders.metadata i large
      let bytes := h.bytes.toArray
      let suffix : Bytes := List.replicate 64 129
      let data := bytes ++ suffix.toArray
      let work := if h.base.flag 1 then h.core.length else 0
      let mut scores := #[]
      for size in [1,16,256,4096] do
        let first ← runScan Skip.scanner Skip.nested "nested" 137 size data bytes.size
        let last ← runScan Skip.Compact.scanner Skip.numbered "relay" 57 size data bytes.size
        scores := scores.push first |>.push last
      let label := if large then "large" else "short"
      for v in scores do
        let keep := !scores.any (fun y => y.better v)
        IO.println s!"{i},{label},{bytes.size},{work},{v.layout},{v.chunk},{v.calls},{v.ahead},{v.observed},{v.capacity},{keep}"
    (← IO.getStdout).flush
