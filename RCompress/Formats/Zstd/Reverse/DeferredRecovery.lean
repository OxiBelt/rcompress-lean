import RCompress.Formats.Zstd.Reverse.DeferredAdmission
import RCompress.Formats.Zstd.Reverse.MergeFrames

namespace RCompress.Zstd.Backward.Deferred
open LZ Wave Wave.Joint

def tokens (q : Search.Query) := (chosen q).map (·.tokens)

theorem prices {q : Search.Query} (ok : Fuse.ReadyQuery q) :
    (tokens q).map (Fuse.fee q) = (chosen q).map view := by
  rw [tokens,List.map_map]
  exact List.map_congr_left (fun _ hit => (fine ok.wide (member hit)).2.2.1.symm)

def planner : Fuse.Planner where
  plans := tokens
  good ok hit := by
    obtain ⟨x,seen,rfl⟩ := List.mem_map.mp hit
    exact good ok.wide ok.small (member seen)
  exact := by
    intro q p ok
    rw [prices ok]
    exact physical ok

def batch (q : Joined.Request) := Fuse.Wire.options planner (Search.Wire.fresh q)

variable {r : Joined.Request} {a : Fuse.Wire.Action} {p : Price}

theorem framed (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (deep : r.work.Full) :
    p ∈ (batch r).map (Fuse.Wire.framed r) ↔ Project.Minimal (Search.Wire.FramePrice r) p :=
  Fuse.Wire.frame_frontier wide small deep

theorem roundtrip (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (hit : a ∈ batch r) (mode : WindowRule) (credit : Nat) :
    Zstd.decode (Group.profile mode) credit (Fuse.Wire.frame r a) =
      if r.source.length ≤ credit then some r.source else none := by
  split
  next enough => exact Fuse.Wire.roundtrip wide small hit mode enough
  next low => exact Fuse.Wire.refused wide small hit mode (Nat.lt_of_not_ge low)

end RCompress.Zstd.Backward.Deferred
