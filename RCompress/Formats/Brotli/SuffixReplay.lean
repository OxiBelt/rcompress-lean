import RCompress.Formats.Brotli.SuffixTrace
import RCompress.Formats.Brotli.TrackedSequence

namespace RCompress.Brotli.Retention
open Wire Resize FirstPad

variable {e : Environment} {b k p : Nat} {kind : Kind} {h out : History}
  {ss : List Site} {bs : Bits} {flag : Bool} {mark : Option Nat}

theorem content (ok : Content e p h kind out bs ss)
    (same : Preserves e.window e.sources.lz.size b k ss) (q : Nat) :
    Content (change e b k) q h kind out (adjust p q (alignedKind kind) bs) ss := by
  have shift {n raw bits} (yes : (alignedLiteral p n).accepts raw bits) :
      (alignedLiteral q n).accepts raw (adjust p q (some 0) bits) := by
    refine ⟨yes.1,?_⟩
    rw [yes.2]
    exact earlier p q [] (Wire.unpack raw)
  cases ok with
  | empty => exact .empty
  | skip valid => exact .skip (shift valid)
  | literals valid => exact .literals (shift valid)
  | commands valid => exact .commands (compressed valid same)

theorem piece (ok : Piece e p h flag out bs ss mark)
    (same : Preserves e.window e.sources.lz.size b k ss) (q : Nat) :
    Piece (change e b k) q h flag out (adjust p q mark bs) ss mark := by
  cases ok with
  | block tag data =>
    rw [behind]
    exact .block tag (content data same _)

theorem replay (ok : Tracked e p h out bs ss mark)
    (same : Preserves e.window e.sources.lz.size b k ss) (q : Nat) :
    Tracked (change e b k) q h out (adjust p q mark bs) ss mark := by
  induction ok generalizing q with
  | last step => exact .last (piece step same _)
  | @more p _ _ _ a _ _ _ m n step later ih =>
    obtain ⟨first,tail⟩ := split.mp same
    rw [transport step.fit later.fit]
    have new := piece step first q
    have after := ih tail (q+(adjust p q m a).length)
    have eq : connect m (adjust p q m a).length n = connect m a.length n := by
      cases m <;> rfl
    rw [← eq]
    exact .more new after

end RCompress.Brotli.Retention
