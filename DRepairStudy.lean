import RCompress.Formats.Deflate.DonorClasses

open RCompress Deflate Deflate.Variant Deflate.Variant.Donor Wire LZ

namespace DRepairStudy

def save (dir : System.FilePath) (name : String) (xs : Bytes) :=
  IO.FS.writeBinFile (dir / name) ⟨xs.toArray⟩

def test (dir : System.FilePath) (name : String) (xs : Bytes) (ts : List Token) : IO Unit := do
  let b := Proposal.input ts
  let bins := tally ts
  let mut raw : Option Bytes := none
  let mut edits := 0
  let mut bags := 0
  let mut keys := 0
  let mut probes := 0
  if h : Proposal.eligible b then
    let base : Base b := Proposal.prepared h
    let all := candidates b bins
    edits := all.length
    bags := (Partition.cache (Group.key base) (score bins) all).length
    keys := (Compact.survivors base ts).length
    for x in all do
      let bs := Describe.batches (Describe.Joint.input (revise base x.property))
      probes := probes + (Describe.Pulse.JointKey.Bucket.schedule bs).length
    raw := Proposal.launch base ts
    unless raw.isSome && 0 < keys && keys ≤ bags && bags ≤ edits && probes ≤ 140*edits do
      throw <| IO.userError "table"
  let regular := Proposal.regular ts
  let result := Proposal.compare regular raw
  let candidate := raw.getD regular
  let gz := Gzip.wrap {} xs result
  let zz := Zlib.wrap none 1 xs result
  let suffix : Bytes := [94,3,201]
  unless result.length == min regular.length candidate.length &&
      inflate xs.length candidate == some xs &&
      Gzip.readMember xs.length (gz++suffix) == some (xs,suffix) &&
      Zlib.read none xs.length (zz++suffix) == some (xs,suffix) &&
      (Gzip.decode (xs.length-1) gz).isNone do throw <| IO.userError "wrapper"
  save dir (name++".data") xs
  save dir (name++".gz") gz
  save dir (name++".zz") zz
  save dir (name++".trial.gz") (Gzip.wrap {} xs candidate)
  IO.println s!"{name},{xs.length},{ts.length},{count258 ts},{edits},{bags},{keys},{probes},{regular.length},{candidate.length},{result.length}"
  (← IO.getStdout).flush

end DRepairStudy

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD ".lake/drepair"
  IO.FS.createDirAll dir
  IO.println "input,source,tokens,uses258,edits,bags,keys,reads,regular,trial_or_regular,chosen"
  if args.length ≤ 1 then
    for (m,n,s) in Proposal.cases do
      let (xs,ts) := Proposal.synthetic m n s
      DRepairStudy.test dir s!"{m}-{n}-{s}" xs ts
  else
    for name in args.tail do
      let xs := (← IO.FS.readBinFile name).toList
      let ts := (Training.shortest 65536 16).tokens [] xs
      DRepairStudy.test dir ((System.FilePath.mk name).fileName.getD "source") xs ts
