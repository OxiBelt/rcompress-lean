import RCompress.Formats.Zstd.Reverse.PriceSelection
import RCompress.Formats.Zstd.Reverse.MergeVectors

namespace RCompress.Zstd.Backward.Deferred.Dispatch
open LZ Wave Wave.Joint

structure Choice where
  reduced : Bool
  cutoff : Nat
  deriving DecidableEq, Repr

def pick (x : Choice) :=
  if x.reduced then Reduce.grouped x.cutoff else Route.planner Route.combined x.cutoff

def variablePlan (choose : Search.Query → Choice) : Fuse.Planner where
  plans q := (pick (choose q)).plans q
  good := fun {q} {_} ok hit => (pick (choose q)).good ok hit
  exact := fun {q} {_} ok => (pick (choose q)).exact ok

def options (choose : Search.Query → Choice) (r : Joined.Request) :=
  Fuse.Wire.options (variablePlan choose) (Search.Wire.fresh r)

variable {r : Joined.Request} {a : Fuse.Wire.Action} {p : Price}

theorem invariant (one two : Search.Query → Choice)
    (wide : 0 < r.width) (small : r.source.length ≤ 131072) :
    p ∈ (options one r).map (Fuse.Wire.framed r) ↔
      p ∈ (options two r).map (Fuse.Wire.framed r) :=
  (Fuse.Wire.price_iff wide small Search.baseline).trans
    (Fuse.Wire.price_iff wide small Search.baseline).symm

theorem result (choose : Search.Query → Choice) (wide : 0 < r.width)
    (small : r.source.length ≤ 131072) (hit : a ∈ options choose r)
    (rule : WindowRule) (k : Nat) :
    Zstd.decode (Group.profile rule) k (Fuse.Wire.frame r a) =
      if r.source.length ≤ k then some r.source else none := by
  split
  next yes => exact Fuse.Wire.roundtrip wide small hit rule yes
  next no => exact Fuse.Wire.refused wide small hit rule (Nat.lt_of_not_ge no)

theorem full (choose : Search.Query → Choice) (wide : 0 < r.width)
    (small : r.source.length ≤ 131072) (complete : r.work.Full) :
    p ∈ (options choose r).map (Fuse.Wire.framed r) ↔
      Project.Minimal (Search.Wire.FramePrice r) p :=
  Fuse.Wire.frame_frontier wide small complete

end RCompress.Zstd.Backward.Deferred.Dispatch
