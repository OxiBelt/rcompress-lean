import RCompress.Formats.Deflate.Learned.LearnedVectors

open RCompress LZ Deflate Deflate.Learned

namespace JLongVectorStudy

def hex (xs : Bytes) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList (xs.flatMap fun x =>
    [digits[x.toNat/16]?.getD '?',digits[x.toNat%16]?.getD '?'])

def header : Gzip.Header :=
  { base := {flags := 30},extra := [65,66,2,0,7,9],name := [97,98],comment := [75] }

theorem valid_header : header.Valid := by
  simp [header,Gzip.Header.Valid,Gzip.Base.Valid,Gzip.Base.flag,Gzip.Extra,Gzip.Text]
  all_goals decide +kernel

def save (root : System.FilePath) (name : String) (xs : Bytes) :=
  IO.FS.writeBinFile (root / name) ⟨xs.toArray⟩

end JLongVectorStudy
open JLongVectorStudy

def verify (root : System.FilePath) (label : String) (b : Model) (r : Learned.Request)
    (ts : List Token) : IO Unit := do
  let h := r.history
  let d := if h.isEmpty then none else some h
  let v := r.source
  let raw := b.raw ts
  let zz := b.zlib d 2 ts v
  let issues := Wave.Direct.Period.cost r.width r.work.cap ts
  unless readStream .complete 32768 h v.length raw == some (v,[]) &&
      Zlib.decode d v.length zz == some v do throw <| IO.userError "stream"
  save root (label++".bin") v
  save root (label++".raw") raw
  save root (label++".zz") zz
  let mut member := "-"
  if h.isEmpty then
    let gz := b.gzip JLongVectorStudy.header ts v
    unless Gzip.decode v.length gz == some v do throw <| IO.userError "member"
    save root (label++".gz") gz
    member := toString gz.length
  else save root (label++".dict") h
  IO.println s!"{label},{h.length},{v.length},{r.width},{b.bitCount ts},{issues},{raw.length},{zz.length},{member},{hex raw}"

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/learned-rounding"
  IO.FS.createDirAll root
  IO.println "name,preset,source,width,bits,issues,raw,zlib,gzip,raw_hex"
  for f in [false,true] do
    for w in [4,71] do
      let req := Learned.Run.atWidth f w
      for k in [:8] do
        verify root s!"run-{f}-{w}-{k}" (Learned.Run.book f) req (Learned.Run.place f w k)
  for (label,b,r,first,last) in
      [("plain",Round.studyBook,Round.request,Round.compressed,Round.plain),
       ("seed",Seeded.studyBook,Seeded.request,Seeded.compressed,Seeded.plain),
       ("seven",Seven.studyBook,Seven.request,Seven.compressed,Seven.plain)] do
    verify root (label++"-copy") b r first
    verify root (label++"-literal") b r last
