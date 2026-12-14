import RCompress.Formats.Deflate.SpliceAdmit
import RCompress.Formats.Deflate.SplicePack
import RCompress.Cost.SpliceBytes

namespace RCompress.Deflate.Splice
open Wire

/-- Exact pair of complete payloads with independent histories on
    the right. Neither output nor the initial history is materialized. -/
def join (r : Dynamic.Rule) (w base k : Nat) (a b : Bytes) : Option Bytes := do
  let (as,s) ← rawRead r w base k a
  let (bs,_) ← rawRead r w 0 (k-s.size) b
  return output (as++bs)

variable {r : Dynamic.Rule} {w k : Nat} {a b out h x y : Bytes}
    {ps qs : List Piece} {s t : LZ.Credit.Span}

theorem Accept.length (u : Accept r w h a ps s x) : a.length = price ps := by
  obtain ⟨⟨_,_,shape,short,_⟩⟩ := u
  exact body_length shape.consumed short

def result (ps qs : List Piece) :=
  if saves (encode 0 ps).length (lead qs) then 1 else 0

theorem size (left : Accept r w h a ps s x) (right : Accept r w [] b qs t y) :
    (output (ps++qs)).length + result ps qs = a.length+b.length := by
  rw [written,left.length,right.length]
  exact joined ps qs

theorem merged (left : Accept r w h a ps s x) (right : Accept r w [] b qs t y) :
    Stream r w h (x++y) (output (ps++qs)) := by
  rw [written]
  exact (left.actual.2.1.combine right.actual.2.1).stream (by simp [left.actual.2.2.1])

theorem sound (ok : join r w h.length k a b = some out) :
    ∃ x y, Stream r w h x a ∧ Stream r w [] y b ∧ (x++y).length ≤ k ∧
      Stream r w h (x++y) out ∧
      (out.length = a.length+b.length ∨ out.length+1 = a.length+b.length) := by
  obtain ⟨⟨as,s⟩,l,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨bs,t⟩,g,done⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨x,left,le⟩ := recognized.mp l
  obtain ⟨y,right,lim⟩ := (recognized (h := [])).mp g
  cases done
  refine ⟨x,y,left.actual.1,right.actual.1,?_,merged left right,?_⟩
  · have := left.actual.2.2.2;rw [List.length_append];omega
  · have price := size left right
    unfold result at price
    split at price <;> omega

theorem combine (left : Stream r w h x a) (right : Stream r w [] y b)
    (le : (x++y).length ≤ k) :
    ∃ out, join r w h.length k a b = some out ∧ Stream r w h (x++y) out := by
  rw [List.length_append] at le
  obtain ⟨as,s,read,ok⟩ := runs left (k := k) (by omega)
  have len := ok.actual.2.2.2
  obtain ⟨bs,t,read2,next⟩ := runs right (k := k-s.size) (by omega)
  exact ⟨_,by simp only [join,read,Option.bind_eq_bind,Option.bind_some,
    show rawRead r w 0 (k-s.size) b = some (bs,t) from read2,
    Option.pure_def],merged ok next⟩

theorem possible : (∃ out, join r w h.length k a b = some out) ↔
    ∃ x y, Stream r w h x a ∧ Stream r w [] y b ∧ (x++y).length ≤ k := by
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨_,_,a,b,le,_⟩ := sound ok
    exact ⟨_,_,a,b,le⟩
  · rintro ⟨_,_,a,b,le⟩
    obtain ⟨_,hit,_⟩ := combine a b le
    exact ⟨_,hit⟩

end RCompress.Deflate.Splice
