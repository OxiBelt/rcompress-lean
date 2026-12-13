import RCompress.Cost.QuotaExact
import RCompress.Cost.Evicted
import RCompress.Cost.PhaseReads
import RCompress.Formats.Brotli.Builtin

open RCompress Wire LZ Brotli Brotli.Rolling
namespace HistoryStudy

def data (n salt : Nat) := (List.range n).map fun i => UInt8.ofNat (i*193+i/7+salt)

def vectors (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let some std := standard | throw <| IO.userError "standard"
  for k in [1,2,3,4,16,63,128,511,1008] do
    let x := data k 31
    let dict := data k 43
    let history := x++Eviction.suffix k
    let result := history++dict++x
    for (name,d) in [("spill",dict),("control",dict++x)] do
      let src := { ordinary std with lz := d.toArray }
      let wire := Link.bits Eviction.win history d.length (k+k)
      unless decode std.context src true result.length wire == some result &&
          decode std.context src true (result.length-1) wire == none &&
          decode std.context src true result.length wire.dropLast == none do
        throw <| IO.userError s!"backfill {k}"
      IO.FS.writeBinFile (dir / s!"{name}-{k}.br") ⟨wire.toArray⟩
      IO.FS.writeBinFile (dir / s!"{name}-{k}.dict") ⟨d.toArray⟩
      IO.FS.writeBinFile (dir / s!"{name}-{k}.bin") ⟨result.toArray⟩
      IO.println s!"{name},{k},{d.length},{wire.length},{result.length}"

def staged (w : Nat) (bytes : Bytes) (cut : Nat) : Tape :=
  let s := Tape.mk (Ring.create 0) #[]
  let seen := (s.append (bytes.take cut)).drain w
  seen.append (bytes.drop cut)

def gridTest : IO Unit := do
  let mut grids := 0
  let mut pairs := 0
  for n in [:49] do
    let axis := List.range (n+1)
    let all := axis.flatMap fun q => (axis.filter (fun b => n ≤ q*b)).map (q,·)
    let brute := all.filter fun (q,b) =>
      !all.any fun (x,y) => x ≤ q && y ≤ b && (x < q || y < b)
    let found := Pull.generate n
    unless brute.length == found.length && brute.all found.contains &&
        found.eraseDups.length == found.length do throw <| IO.userError s!"grid {n}"
    for q in axis do
      for b in axis do
        unless Pull.selected n q b == brute.contains (q,b) do throw <| IO.userError "membership"
        pairs := pairs+1
    grids := grids + brute.length
  IO.println s!"{pairs} capacity pairs, {grids} minima, {(Pull.generate 16777216).length} full-size minima"

def printGrid (n : Nat) : IO Unit := do
  IO.println "capacity,pulls"
  for (q,b) in Pull.generate n do IO.println s!"{q},{b}"

def oracle : IO Unit := do
  gridTest
  let dict := (data 8 77).toArray
  let mut copies := 0
  let mut pieces := 0
  let mut localOnly := 0
  let mut rotated := 0
  let mut reads := 0
  for w in [:10] do
    for length in [:13] do
      let h := data length 99
      for cut in [:length+1] do
        let t := staged w h cut
        let t := if cut > w && w > 0 then
            let old := staged w h w
            let ahead := (old.out.extract 0 (cut-w))
            let cyclic := old.base.bulk w ahead
            Tape.mk cyclic (h.drop cut).toArray
          else t
        unless t.base.cells.size == min w cut do throw <| IO.userError "capacity"
        for j in [:9] do
          let localCount := min w h.length
          let d := localCount+j
          if d == 0 then continue
          let a := Snapshot.mk t dict j localCount
          let source := dict.toList ++ retain w h
          for n in [0,1,2,j,d-1,d,d+1,2*d,3*d+2] do
            let expected := scalar source d n
            let full := fromDictionary dict h.toArray d j n
            let issued := cross t dict d j n
            unless full.toList == h++expected &&
                issued.out.toList == h.drop cut ++ expected &&
                (issued.drain w).base.retained == retain w (h++expected) do
              throw <| IO.userError "chronological replay"
            let totals := Reads.requests a n
            unless totals == ((List.range n).countP (Reads.dictionary a),
                (List.range n).countP (Reads.ring a),(List.range n).countP (Reads.staged a)) do
              throw <| IO.userError "reads"
            for off in [0,n/2,n] do
              let q := d+1
              let actual := (Source.cycle a n).read off q
              unless actual.1.toList == (expected.drop off).take q && actual.2 == min n (off+q) do
                throw <| IO.userError "partial"
              pieces := pieces+1
            unless (Source.waves a 0 3 n).1 == expected do throw <| IO.userError "lanes"
            copies := copies+1
            reads := reads+n
            if j == 0 then localOnly := localOnly+1
            if t.base.cursor > 0 then rotated := rotated+1
  IO.println s!"{copies} copies, {pieces} pulls, {localOnly} local, {rotated} rotated, {reads} source reads"

structure Point where
  name : String
  quota : Nat
  calls : Nat
  dict : Nat
  ring : Nat
  later : Nat

def dominates (a b : Point) :=
  a.quota ≤ b.quota && a.calls ≤ b.calls && a.dict ≤ b.dict && a.ring ≤ b.ring && a.later ≤ b.later &&
    (a.quota < b.quota || a.calls < b.calls || a.dict < b.dict || a.ring < b.ring || a.later < b.later)

def curves : IO Unit := do
  IO.println "retained,dictionary,length,policy,peak,calls,dictReads,ringReads,feedbackReads,frontier"
  for w in [0,1008,65520,4194288] do
    for j in [0,1,64,4096,65536] do
      let d := w+j
      if d == 0 then continue
      for n in [64,1024,d,d+1,3*d+7,16777216].filter (· ≥ 2) |>.eraseDups do
        let direct := Reads.tally d j n
        let first := min j n
        let mut pool := [Point.mk "stage" n 1 first (min w (n-first)) (n-d)]
        for q in [1,16,256,4096,65536,n].filter (· ≤ n) |>.eraseDups do
          pool := Point.mk "pull" q ((n+q-1)/q) direct (n-direct) 0 :: pool
        for a in pool do
          let ok := !(pool.any (dominates · a)) && Pull.selected n a.quota a.calls
          unless a.dict + a.ring + a.later == n do throw <| IO.userError "accounting"
          IO.println s!"{w},{j},{n},{a.name},{a.quota},{a.calls},{a.dict},{a.ring},{a.later},{ok}"

end HistoryStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--vectors",dir] => HistoryStudy.vectors dir
  | ["--oracle"] => HistoryStudy.oracle
  | ["--grid",n] => HistoryStudy.printGrid (n.toNat?.getD 0)
  | ["--curves"] => HistoryStudy.curves
  | _ => throw <| IO.userError "HistoryStudy --vectors DIR | --oracle | --curves | --grid N"
