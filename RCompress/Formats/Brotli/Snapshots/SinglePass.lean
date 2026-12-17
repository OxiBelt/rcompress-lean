import RCompress.Formats.Brotli.Snapshots.CombinedStep

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

namespace Online

def feed (k : Nat) (s : Buffer) (vs : List UInt64) := vs.foldlM (add k) s

def build (k : Nat) (vs : List UInt64) : Option Buffer := feed k {} vs

theorem feeding {k : Nat} {s out : Buffer} {seen vs : List UInt64}
    (ok : bufferOK k seen s) (done : feed k s vs = some out) : bufferOK k (seen++vs) out := by
  induction vs generalizing s seen with
  | nil => cases done;simpa
  | cons x xs ih =>
    change ((add k s x).bind fun next => feed k next xs) = some out at done
    obtain ⟨next,hit,more⟩ := Option.bind_eq_some_iff.mp done
    have valid := ih (step ok hit) more
    simpa using valid

theorem invariant {k : Nat} {s : Buffer} {vs : List UInt64}
    (done : build k vs = some s) : bufferOK k vs s :=
  feeding (empty k) done

theorem resumed (k : Nat) (s : Buffer) (xs ys : List UInt64) :
    feed k s (xs++ys) = (feed k s xs).bind (fun mid => feed k mid ys) := List.foldlM_append

theorem output {k : Nat} {s : Buffer} {vs : List UInt64} (h : build k vs = some s) :
    s.stream.size = vs.length ∧
    ∀ i : Nat, s.stream[i]?.bind (fun j => s.table[j]?) = vs[i]? := by
  obtain ⟨table,_,stream,_⟩ := invariant h
  constructor
  · simpa [ranks] using congrArg List.length stream
  · intro i
    have exact := atIndex table i
    rw [←stream] at exact
    simpa using exact

end Online

end Palette

end RCompress.Brotli.Snapshots
