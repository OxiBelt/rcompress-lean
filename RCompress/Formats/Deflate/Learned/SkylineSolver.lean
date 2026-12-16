import RCompress.Formats.Deflate.Learned.SkylinePicker
import RCompress.Formats.Deflate.Learned.LearnedBytes

namespace RCompress.Deflate.Learned.Skyline.Schedule
open LZ Wave Wave.Joint

/-- Unrestricted fallback preserves the pre-existing depth and allowance. -/
def solve (b : Model) (r : Request) (m : Method) :=
  if h : 0 < r.width ∧ 2*r.width-2 ≤ r.work.cap then
    Gate.run r.work (picker b r m h.1 h.2)
  else sparse b r

variable {b : Model} {r : Request} {m : Method} {p : Price} {x : Entry}

theorem certified (b : Model) (wide : 0 < r.width) (m : Method) :
    Final b r r.work.routes (solve b r m) := by
  unfold solve
  split
  next => exact transfer (Gate.solved r.work _ wide)
  next => exact sparse_ok b wide

theorem agreement (b : Model) (r : Request) (m : Method) :
    solve b r m = solve b r .scalar := by
  have eq : edges b r m = edges b r .scalar := funext (identical b r m)
  unfold solve
  split
  · simp only [picker,eq]
  · rfl

theorem no_loss (wide : 0 < r.width) :
    p ∈ (solve b r m).map Solution.price ↔ p ∈ (baseline b r).map Solution.price :=
  same (certified b wide m) (ready b wide)

theorem global (wide : 0 < r.width) (deep : r.work.Full) :
    p ∈ (solve b r m).map Solution.price ↔ p ∈ oracle b r :=
  (optimal (fun _ h => h) (full deep (certified b wide m))).trans reference.symm

theorem bytes (wide : 0 < r.width) (deep : r.work.Full) :
    p ∈ (project (solve b r m)).map bytePrice ↔ p ∈ byteOracle b r :=
  (prices (fun _ h => h) wide (full deep (certified b wide m))).trans oracle_byte.symm

theorem delivered (wide : 0 < r.width) (hit : x ∈ solve b r m)
    {credit : Nat} (enough : r.source.length ≤ credit) (tail : Bytes) :
    readStream .complete 32768 r.history credit (b.raw x.tokens ++ tail) = some (r.source,tail) :=
  (witness r.sound wide (certified b wide m) hit).decode enough tail

end RCompress.Deflate.Learned.Skyline.Schedule
