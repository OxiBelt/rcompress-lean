import RCompress.Formats.Deflate.Learned.LearnedProbes
import RCompress.Algorithms.Waves.SuffixBitmap

namespace RCompress.Deflate.Learned.Quote
open LZ Wave Wave.Joint

abbrev Index := Local.Marked (Row Unit Unit)

def horizon (r : Request) := min 258 r.source.length

def row (r : Request) (rate : Token → Nat) (i : Nat) (q : Index) :=
  let a := r.work.restricted
  if i < a.input.size then
    (Row.order Unit Unit).prune ((a.edges i).flatMap
      (hinted q.live rate r.width r.work.cap i (fun j => q.rows.read [] (j-i))))
  else [Row.empty (Flat.tariff rate 0)]

def scan (r : Request) (rate : Token → Nat) : Nat → Index
  | 0 => Local.Marked.init (horizon r)
  | d+1 =>
    let old := scan r rate d
    old.push (row r rate (r.work.restricted.input.size-d) old)

variable (r : Request) (rate : Token → Nat)

theorem sufficient : Ring.Enough r.work.restricted r.history.length (horizon r) := by
  have h := Ring.defaultSlots r.work.restricted r.work.history.length
  rw [r.work.remaining] at h
  exact h

theorem shape (d : Nat) : (scan r rate d).Valid (horizon r) := by
  induction d with
  | zero => exact Local.Marked.start _
  | succ d ih => exact Local.Marked.next ih _

theorem row_eq {i : Nat} (after : r.history.length ≤ i) {q : Index}
    (ok : q.Valid (horizon r)) : row r rate i q = push r rate i q.rows := by
  simp only [row,push]
  split
  · congr 1
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro t hit
    have small := sufficient r i after t hit
    have pos := (edgeBounds hit).1
    apply same_hint
    rw [live,Nat.add_sub_cancel_left]
    exact ok.exact _ (by omega) small
  · rfl

theorem cached {d : Nat} (room : d ≤ r.source.length) :
    (scan r rate d).rows = loop r rate (horizon r) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have remaining : r.work.restricted.input.size-r.history.length = r.source.length :=
      r.work.remaining
    rw [scan,loop]
    simp only [Local.Marked.push,row_eq r rate (i := r.work.restricted.input.size-d) (by omega) (shape r rate d),ih (by omega)]

set_option exponentiation.threshold 260 in
theorem small (d : Nat) : (scan r rate d).marks < 2^258 :=
  Nat.lt_of_lt_of_le (shape r rate d).bound
    (Nat.pow_le_pow_right (by decide) (Nat.min_le_left 258 r.source.length))

def masked (b : Model) (k : Layout) (r : Request) :=
  let rate := reader b k
  let q := scan r rate r.source.length
  Joint.finish (Flat.tariff rate b.fixed) (row r rate r.history.length q)

theorem identity (b : Model) (k : Layout) : masked b k r = fused b k r := by
  have remaining : r.work.restricted.input.size-r.history.length = r.source.length :=
    r.work.remaining
  simp only [masked,fused,solver,row_eq r _ (Nat.le_refl _) (shape ..),
    cached r _ (Nat.le_refl _),remaining]
  rfl

theorem optimal (b : Model) (k : Layout) (wide : 0 < r.width) :
    Final b r r.work.routes (masked b k r) := by
  rw [identity]
  exact valid b k r wide

end RCompress.Deflate.Learned.Quote
