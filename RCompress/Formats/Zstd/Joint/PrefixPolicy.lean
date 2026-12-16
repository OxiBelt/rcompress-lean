import RCompress.Formats.Zstd.Joint.PrefixFrontiers
import RCompress.Algorithms.Waves.PreferenceTrace

namespace RCompress.Zstd.Joined.Stored.Compact.Context
open LZ Wave Joint Box

theorem equal_state {u : Bool} {x y : Ledger} {i : Nat} (same : x.state = y.state) :
    Lower u i x y ↔ x.bits ≤ y.bits := by
  constructor
  · intro low
    have h := low.1
    simp only [Context.terminal,eval,same] at h
    omega
  · exact fun h => from_box (Box.same same h u i)

def dispatch (k : Nat) (u : Bool) (i : Nat) (x y : Ledger) :=
  if x.state = y.state then decide (x.bits ≤ y.bits)
  else if i < k then fast u i x y else Sweep.decideAt u i x y

theorem dispatch_iff (k : Nat) (u : Bool) (i : Nat) (x y : Ledger) :
    dispatch k u i x y ↔ Lower u i x y := by
  rw [dispatch]
  split
  next eq => exact decide_eq_true_eq.to_iff.trans (equal_state eq).symm
  split
  · exact fast_iff
  · exact Sweep.decision

def mixed (k : Nat) : Method := ⟨dispatch k,dispatch_iff k⟩

theorem invariant (k : Nat) (r : Request) : (mixed k).options r = ordered.options r :=
  Method.same_frames ..

end RCompress.Zstd.Joined.Stored.Compact.Context
