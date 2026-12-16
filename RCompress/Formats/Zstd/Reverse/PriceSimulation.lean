import RCompress.Formats.Zstd.Reverse.PriceNormal
import RCompress.Formats.Zstd.Reverse.DeferredTransition

namespace RCompress.Zstd.Backward.Deferred.Reduce
open LZ

def apply (t : Token) (s : Pattern) :=
  let u := Pattern.update t s
  let z := reduce u
  (z.1,(Deferred.next t s.book).2+z.2)

theorem law {s : Pattern} (ok : s.Valid) (t : Token) :
    (apply t s).1.Valid ∧ Canonical (apply t s).1 ∧
    (apply t s).1.book.isEmpty = (Deferred.next t s.book).1.isEmpty := by
  have h := reduced (Pattern.valid ok t)
  exact ⟨h.valid,canonical _,h.empty.trans (congrArg List.isEmpty (Pattern.commutes ok t))⟩

theorem literal_cost {s : Pattern} (ok : s.Valid) (b : UInt8) (r : Repeats) (l : Nat) :
    let z := apply (.lit b) s
    z.2 + due z.1.book r l = due s.book r (l+1) := by
  have h := (reduced (Pattern.valid ok (.lit b))).amount r l
  rw [Pattern.commutes ok] at h
  change (0+_) + _ = _
  rw [Nat.zero_add]
  exact h.trans (Deferred.step ..)

theorem copy_cost {s : Pattern} (ok : s.Valid) (d n : Nat) (r : Repeats) (l : Nat) :
    let z := apply (.copy d n) s
    z.2 + due z.1.book r l =
      Anchor.charge s.book.isEmpty (Anchor.least r ⟨l,d⟩) + due s.book (Zstd.move r d) 0 := by
  have h := (reduced (Pattern.valid ok (.copy d n))).amount r l
  rw [Pattern.commutes ok] at h
  let tail := Deferred.collect d s.book
  have get : tail.2 + due tail.1 r l = due s.book (Zstd.move r d) 0 :=
    Deferred.agrees (Pattern.legal ok).1 ..
  let u := reduce (Pattern.update (.copy d n) s)
  change u.2 + due u.1.book r l =
    (Entry.start d s.book.isEmpty).pay r l + due tail.1 r l at h
  rw [Entry.origin] at h
  change (tail.2+u.2) + due u.1.book r l = _
  omega

end RCompress.Zstd.Backward.Deferred.Reduce
