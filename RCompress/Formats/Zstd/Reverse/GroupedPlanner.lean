import RCompress.Formats.Zstd.Reverse.DeferredWire
import RCompress.Formats.Zstd.Reverse.DeferredPlanner
import RCompress.Formats.Zstd.Reverse.GroupedCode
import RCompress.Algorithms.Waves.GroupedRing

namespace RCompress.Zstd.Backward.Deferred.Route
open LZ Wave Wave.Joint

abbrev Hash := Deferred.State → UInt64

def root (h : Hash) (cut : Nat) (r : Joined.Request) :=
  Grouped.root h cut (Bank.core r Zstd.initial) r.work.restricted r.width r.work.cap 0
    (Joint.Ring.horizon r.work.restricted 0)

def select (h : Hash) (cut : Nat) (q : Search.Query) :=
  Bank.selected q.task (root h cut q.task) q.start

theorem root_same (h : Hash) (cut : Nat) (r : Joined.Request) :
    root h cut r = Bank.prepare r := by
  rw [root,Grouped.root_eq,Bank.prepare]
  have enough := Joint.Ring.defaultSlots r.work.restricted r.work.history.length
  rw [r.work.remaining] at enough
  exact (Joint.Ring.equal (Joint.Ring.sharp.mp (Nat.le_refl _))).trans
    (Joint.Ring.equal enough).symm

theorem equal (h : Hash) (cut : Nat) (q : Search.Query) :
    select h cut q = Deferred.tokens q := by
  rw [select,root_same]
  exact Bank.same_plans q

def planner (h : Hash) (cut : Nat) : Fuse.Planner where
  plans := select h cut
  good := by
    intro q ts ok hit
    rw [equal] at hit
    exact Deferred.planner.good ok hit
  exact := by
    intro q p ok
    rw [equal]
    exact Deferred.planner.exact ok

def options (h : Hash) (cut : Nat) (r : Joined.Request) :=
  Fuse.Wire.options (planner h cut) (Search.Wire.fresh r)

theorem same (h : Hash) (cut : Nat) (r : Joined.Request) :
    options h cut r = Deferred.batch r := by
  simp only [options,Deferred.batch,Fuse.Wire.options,Fuse.Wire.choices,planner,Deferred.planner,equal]

theorem output (h : Hash) (cut : Nat) (r : Joined.Request) {a : Fuse.Wire.Action}
    (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (hit : a ∈ options h cut r) (rule : WindowRule) (credit : Nat) :
    Zstd.decode (Group.profile rule) credit (Fuse.Wire.frame r a) =
      if r.source.length ≤ credit then some r.source else none := by
  rw [same] at hit
  exact Deferred.roundtrip wide small hit rule credit

end RCompress.Zstd.Backward.Deferred.Route
