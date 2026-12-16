import RCompress.Formats.Deflate.Learned.LearnedMask

namespace RCompress.Deflate.Learned.Reach
open LZ Wave Wave.Joint

def slots (b : Model) (r : Request) := min (radius b r.work.cap) r.source.length

def next (r : Request) (rate : Token → Nat) (support : Nat) (i : Nat) (q : Quote.Index) :=
  if i < r.work.restricted.input.size ∧ support &&& q.marks = 0 then []
  else Quote.row r rate i q

variable {b : Model} {r : Request} {k : Quote.Layout} {q : Quote.Index} {i : Nat} {t : Token}

theorem zero (bad : ¬b.enabled t) (legal : permitted fixedLL fixedD (some t))
    (k : Quote.Layout) (hint : Nat → Bool) (fetch : Lookup Unit Unit) (w cap i : Nat) :
    Quote.hinted hint (Quote.reader b k) w cap i fetch t = [] := by
  simp [Quote.hinted,Quote.offer,mt (Quote.enabled b k legal).mp bad]

theorem blocked (inside : i < r.work.restricted.input.size)
    (none : mask b r.work.cap &&& q.marks = 0) :
    Quote.row r (Quote.reader b k) i q = [] := by
  rw [Quote.row,ite_eq_left inside]
  have gone : ∀ t ∈ r.work.restricted.edges i, Quote.hinted q.live (Quote.reader b k)
      r.width r.work.cap i (fun j => q.rows.read [] (j-i)) t = [] := by
    intro t hit
    by_cases yes : b.enabled t
    · have dead : ¬q.live t.size := fun live =>
        ((clash b r.work.cap q.marks).mpr ⟨_,possible b hit yes,live⟩) none
      rw [Quote.hinted,ite_eq_right dead]
    · exact zero yes (Quote.edge hit) _ _ _ _ _ _
  rw [List.flatMap_eq_nil_iff.mpr gone]
  rfl

theorem equivalent (b : Model) (k : Quote.Layout) (r : Request) (i : Nat) (q : Quote.Index) :
    next r (Quote.reader b k) (mask b r.work.cap) i q = Quote.row r (Quote.reader b k) i q := by
  rw [next]
  split
  next h => exact (blocked h.1 h.2).symm
  next => rfl

theorem room (b : Model) (r : Request) : slots b r ≤ Quote.horizon r := by
  have := limit b r.work.cap
  unfold slots Quote.horizon
  omega

theorem needed (after : r.history.length ≤ i) (hit : t ∈ r.work.restricted.edges i)
    (enabled : b.enabled t) : 0 < t.size ∧ t.size ≤ slots b r := by
  have pos := (edgeBounds hit).1
  have short := Quote.sufficient r i after t hit
  have small := bound b hit enabled
  unfold Quote.horizon at short
  unfold slots
  omega

end RCompress.Deflate.Learned.Reach
