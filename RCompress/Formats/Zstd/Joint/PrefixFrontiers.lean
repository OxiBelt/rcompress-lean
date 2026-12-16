import RCompress.Formats.Zstd.Joint.PrefixSearch
import RCompress.Formats.Zstd.Joint.FrameSearch
import RCompress.Experiments.HeaderThreshold

namespace RCompress.Zstd.Joined.Stored.Compact.Context.Method
open LZ Wave Joint

def provider (m : Method) : Provider := ⟨m.solutions,m.answer⟩

def options (m : Method) (r : Request) := Wire.options m.provider r

variable (m : Method) {r : Request} {p : Price} {x : Wire.Action}

theorem available (r : Request) :
    ∃ a ∈ m.options r, Under (Wire.fee r a) (Wire.fee r .plain) :=
  Wire.baseline ..

theorem frames (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (deep : r.work.Full) :
    p ∈ (m.options r).map (Wire.framed r) ↔ Project.Minimal (Wire.FramePrice r) p :=
  Wire.frame_frontier wide small deep

theorem emitted (wide : 0 < r.width) (small : r.source.length ≤ 131072) (hit : x ∈ m.options r)
    (rule : WindowRule) (k : Nat) :
    (Wire.frame r x).length = (Wire.framed r x).1 ∧
    Wire.direct r x = some r.source ∧
    Zstd.decode (Group.profile rule) k (Wire.frame r x) =
      if r.source.length ≤ k then some r.source else none := by
  have ⟨len,_,play⟩ := Wire.envelope wide small hit
  refine ⟨len,play,?_⟩
  split
  next yes => exact Wire.roundtrip wide small hit rule yes
  next no => exact Wire.refused wide small hit rule (Nat.lt_of_not_ge no)

theorem same_frames (n : Method) (r : Request) : m.options r = n.options r :=
  congrArg (fun s : Method => s.options r) (unique m n)

end RCompress.Zstd.Joined.Stored.Compact.Context.Method
