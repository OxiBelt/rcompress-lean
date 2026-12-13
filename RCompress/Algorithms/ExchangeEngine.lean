import RCompress.Cost.ExchangeFilter

namespace RCompress.Zstd.Huffman.Exchange
open Literals

variable {b : Book} {xs : Bytes} {old : Option Book} {base : Offer}

def Trial.candidate (t : Trial b) : Proposal :=
  ⟨t.altered,some (Training.emit t.altered)⟩

/-- Exhaustive reference proposes each changed book through the ordinary
    literal writer and rescores the complete streams. -/
def exhaustive (xs : Bytes) (base : Offer) (b : Book) :=
  (Trial.all b).foldl (fun best t => t.candidate.improve xs best) base

def applyOne (xs : Bytes) (o : Summary) (best : Offer) (t : Trial b) : Offer :=
  let size := t.estimate xs.length o
  if size < best.size then
    ⟨size,some t.altered,fun _ => t.candidate.data xs (layout xs.length)⟩
  else best

def select (b : Book) (xs : Bytes) (base : Offer) : Offer :=
  let o := summarize b xs
  let ts := Trial.finalists b xs.length base.size o
  ts.foldl (applyOne xs o) base

def improve (old : Option Book) (xs : Bytes) : Offer :=
  let start := adaptive old xs
  if Training.varied xs then select (Training.book xs) xs start else start

theorem step (many : Training.varied xs) (best : Offer) (t : Trial (Training.book xs)) :
    applyOne xs (summarize (Training.book xs) xs) best t = t.candidate.improve xs best := by
  have live : Supported t.candidate.book.alphabet xs := support t.ok (Training.support xs)
  have used : t.candidate.score xs = some (t.estimate xs.length (summarize (Training.book xs) xs)) :=
    Proposal.scored.mpr ⟨live,Trial.price many t⟩
  rw [applyOne,Proposal.improve,used];rfl

theorem safe (many : Training.varied xs) (cap : xs.length ≤ 131072)
    (start : base.Valid old xs) (ts : List (Trial (Training.book xs))) :
    (ts.foldl (applyOne xs (summarize (Training.book xs) xs)) base).Valid old xs := by
  induction ts generalizing base with
  | nil => exact start
  | cons t ts ih =>
    rw [List.foldl_cons,step many]
    have valid := complete many t.ok
    exact ih (Proposal.improve_ok ⟨_,(Dyadic.send_spec valid).1,valid⟩ start cap)

theorem sound (old : Option Book) (xs : Bytes) (cap : xs.length ≤ 131072) :
    (improve old xs).Valid old xs := by
  rw [improve]
  split
  next many => exact safe many cap (adaptive_ok cap old) _
  next => exact adaptive_ok cap old

def scheme : Scheme := ⟨improve,sound⟩

theorem noLarger (xs : Bytes) (o : Summary) (base : Offer) (ts : List (Trial b)) :
    (ts.foldl (applyOne xs o) base).size ≤ base.size := by
  induction ts generalizing base with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [List.foldl_cons]
    apply Nat.le_trans (ih _)
    rw [applyOne]
    split
    · exact Nat.le_of_lt (by assumption)
    · exact Nat.le_refl _

theorem localBound (old : Option Book) (xs : Bytes) :
    (improve old xs).size ≤ (adaptive old xs).size := by
  rw [improve]
  split
  · exact noLarger ..
  · exact Nat.le_refl _

theorem cheap {t : Trial b} {ts : List (Trial b)} (xs : Bytes) (o : Summary)
    (base : Offer) (mem : t ∈ ts) :
    (ts.foldl (applyOne xs o) base).size ≤ t.estimate xs.length o := by
  induction ts generalizing base with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp mem with rfl|later
    · apply Nat.le_trans (noLarger ..)
      rw [applyOne]
      split
      · exact Nat.le_refl _
      · omega
    · exact ih _ later

theorem priced (many : Training.varied xs) (base : Offer) (x : Trial (Training.book xs)) :
    (select (Training.book xs) xs base).size ≤ x.estimate xs.length (summarize (Training.book xs) xs) := by
  let o := summarize (Training.book xs) xs
  by_cases wins : x.estimate xs.length o < base.size
  · obtain ⟨_,found,le⟩ :=
      Trial.represents (Training.complete many) xs.length base.size o x wins
    exact Nat.le_trans (cheap xs o base found) le
  · exact Nat.le_trans (noLarger ..) (Nat.le_of_not_lt wins)

theorem lower {n : Nat} (ts : List (Trial b)) (o : Summary)
    (start : n ≤ base.size) (each : ∀ x ∈ ts, n ≤ x.estimate xs.length o) :
    n ≤ (ts.foldl (applyOne xs o) base).size := by
  induction ts generalizing base with
  | nil => exact start
  | cons t ts ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp each
    rw [List.foldl_cons]
    apply ih _ tail
    rw [applyOne]
    split
    · exact first
    · exact start

/-- Exact minimum over every active charged/terminal transposition.
    Stream rounding, optional direct weights and fallback are included.
    Tied outputs may carry different trees into a later block. -/
theorem agrees (many : Training.varied xs) (base : Offer) :
    (select (Training.book xs) xs base).size =
      (exhaustive xs base (Training.book xs)).size := by
  let b := Training.book xs
  let o := summarize b xs
  have fn : (fun (v : Offer) (t : Trial b) => t.candidate.improve xs v) =
      applyOne xs (b := b) o := by funext v t; exact (step many v t).symm
  rw [exhaustive,fn]
  apply Nat.le_antisymm
  · exact lower _ o (noLarger ..) (fun t _ => priced many base t)
  · exact lower _ o (noLarger ..) (fun t _ => cheap _ _ _ (Trial.present t))

theorem dominates (old : Option Book) (many : Training.varied xs) (t : Trial (Training.book xs))
    {four : Bool} (fits : Encodable xs.length
      ((Training.emit t.altered).length + (packStreams t.altered four xs).length) four) :
    (improve old xs).size ≤ (fresh t.altered (Training.emit t.altered) four xs).length := by
  simp only [improve,many,↓reduceIte]
  apply Nat.le_trans (priced many _ t)
  rw [Trial.price many]
  unfold fresh
  simp only [List.length_append]
  exact optimistic _ fits

theorem bounded (old : Option Book) (xs : Bytes) (cap : xs.length ≤ 131072)
    (depth : ∀ b, old = some b → b.depth ≤ 11) {next : Option Book} {bytes : Bytes}
    (other : Section old xs next bytes) :
    (improve old xs).size ≤ bytes.length + gap xs.length :=
  Nat.le_trans (localBound ..) (regret cap depth other)

end RCompress.Zstd.Huffman.Exchange
