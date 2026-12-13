import RCompress.Cost.SpanMinimum
import RCompress.Algorithms.Credit.SpanStop
import RCompress.Algorithms.HashGreedy
import RCompress.Formats.Deflate.Tables

open RCompress LZ LZ.Credit

namespace CreditStudy

/-- Direct address trace of a growing output array, without symbol bands
    or the interval formula used in the resource estimator. -/
def oracle (h : Bytes) (ts : List Token) : Option (Bytes × List Nat × Nat) := Id.run do
  let mut buf := h.toArray
  let start := buf.size
  let mut marked := Array.replicate start false
  let mut far := 0
  for t in ts do
    match t with
    | .lit b => buf := buf.push b
    | .copy d n =>
      if d == 0 || d > buf.size || n == 0 then return none
      far := max far d
      for _ in [:n] do
        let i := buf.size-d
        if i < start then marked := marked.set! (start-1-i) true
        buf := buf.push buf[i]!
  return some ((buf.extract start buf.size).toList,(List.range start).filter fun i => marked[i]!,far)

def verify (w : Nat) (h : Bytes) (ts : List Token) : IO (Bytes × Bytes) := do
  let some (xs,used,peak) := oracle h ts | throw <| IO.userError "invalid"
  let quote := Credit.bill ts
  let depth := (used.getLast?.map (·+1)).getD 0
  let values := extract w ts h.toArray
  unless indices ts == used && values == Credit.pack ts h && values.length == used.length &&
      quote == ⟨depth,peak,xs.length⟩ && (effort w ts 0).1 ≤ w && (effort w ts 0).2 ≤ w do
    throw <| IO.userError "summary"
  let seed := Credit.inflate ts values
  unless (oracle seed ts).map Prod.fst == some xs do throw <| IO.userError "restore"
  if depth > 0 then
    unless (oracle seed.tail ts).isNone do throw <| IO.userError "floor"
    let changed := seed.modify 0 (· ^^^ 1)
    unless (oracle changed ts).map Prod.fst != some xs do throw <| IO.userError "oldest"
  return (xs,values)

def next (b : Nat) := Token.lit 42 :: ((List.range' 1 (min 5 b)).flatMap fun d =>
  (List.range' 1 4).map fun n => Token.copy d n)

def binary : IO Unit := do
  let mut examples := 0
  let mut parses := 0
  let mut widths := 0
  for b in [:6] do
    for t in next b do
      for u in next (b+t.size) do
        let ts := [t,u]
        let mut values : List Bytes := []
        let mut results : List Bytes := []
        for key in [:2^b] do
          let h := (List.range b).map fun i => UInt8.ofNat (key >>> i &&& 1)
          let (xs,v) ← verify 5 h ts
          values := v::values
          results := xs::results
          examples := examples+1
        let count := 2^(indices ts).length
        unless values.eraseDups.length == count && results.eraseDups.length == count do
          throw <| IO.userError "binary image"
        for room in [:6] do
          let policy := Limits.mk room 1 4
          let ok := (LZ.decode policy (List.replicate b 0) ts).isSome
          unless ok == decide ((Credit.bill ts).reach ≤ room) do throw <| IO.userError "window"
          widths := widths+1
        parses := parses+1
  IO.println s!"{parses} parses, {examples} histories, {widths} window checks"

def measure (name : String) (h xs : Bytes) : IO Unit := do
  let ts := Graph.encode Deflate.limits 65536 16 h xs
  let (ref,values) ← verify 32768 h ts
  unless ref == xs do throw <| IO.userError "output"
  let summary := Credit.bill ts
  let (touched,positions) := effort 32768 ts 0
  IO.println s!"{name},{h.length},{xs.length},{ts.length},{summary.reach},{summary.seed},{values.length},{touched},{positions}"
  (← IO.getStdout).flush

end CreditStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then CreditStudy.binary
  else
    IO.println "file,history,length,tokens,max_distance,suffix,distinct,examined_tokens,marked_positions"
    if args.isEmpty then
      let h := ((List.range 32768).map fun i => UInt8.ofNat (i*23+i*i/11))
      for n in [3,16,256,4096,32768] do
        CreditStudy.measure s!"front-{n}" h (h.take n)
        CreditStudy.measure s!"tail-{n}" h (h.drop (32768-n))
    for path in args do
      let input := (← IO.FS.readBinFile path).toList
      let mid := input.length/2
      CreditStudy.measure ((System.FilePath.mk path).fileName.getD path)
        (input.take mid) (input.drop mid)
