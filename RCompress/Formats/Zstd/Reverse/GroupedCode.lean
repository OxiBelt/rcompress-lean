import RCompress.Formats.Zstd.Reverse.DeferredRecovery
import RCompress.Algorithms.Waves.GroupedRing
import RCompress.Algorithms.Waves.PreferenceGroups

namespace RCompress.Zstd.Backward.Deferred.Route
open LZ Wave Wave.Joint

/-- Arithmetic keys may collide. They only choose a comparison group. -/
def add (h : UInt64) (n : Nat) := (h * 1099511628211) ^^^ (UInt64.ofNat n + 1)

def flag (b : Bool) : Nat := if b then 1 else 0

def slot : Option Nat → Nat
  | none => 0
  | some x => x+1

def baseKey (s : Deferred.State) :=
  let start := add (add 23 (slot s.base.key.lit)) (slot s.base.key.seq)
  match s.base.late with
  | .raw => start
  | .pending a b n c => add (add (add (add start a) b) n) (flag c)

def includeEntry (h : UInt64) (x : Entry) :=
  let initial := add (add h x.target) (2*flag x.positive + flag x.last)
  match x.prior with
  | .zero => add initial 0
  | .one a => add (add initial 1) a
  | .two a b => add (add (add initial 2) a) b

def entries (s : Deferred.State) := s.openFees.foldl includeEntry 29

def combined (s : Deferred.State) := s.openFees.foldl includeEntry (baseKey s)

def sample (s : Deferred.State) :=
  s.openFees.foldl (fun h x => add h x.target) (baseKey s)

def modes : List (Deferred.State → UInt64) :=
  [fun _ => 0,baseKey,entries,sample,combined]

abbrev Cell := Joint.Row Deferred.State Unit

theorem table_eq (h : Deferred.State → UInt64) (cut : Nat) (q : Search.Query) :
    Grouped.table h cut (machine q).tariff q.task.work.restricted
        q.task.width q.task.work.cap q.task.source.length =
      Joint.build (machine q).tariff q.task.work.restricted
        q.task.width q.task.work.cap q.task.source.length := Grouped.table_eq ..

theorem saved (h : Deferred.State → UInt64) (xs : List Cell) :
    ((Grouped.key h).meter xs).2 ≤ (Joint.Row.order Deferred.State Unit).cost xs :=
  (Grouped.key h).calls xs

end RCompress.Zstd.Backward.Deferred.Route
