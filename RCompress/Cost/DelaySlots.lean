import RCompress.Algorithms.OnlineSchedule

namespace RCompress.Brotli.Encode.Optimal
open Cache

def held (r : Recent) (ps : List Phrase) := (Cache.initial r).scan ps

theorem act (mode : Config) (p : Rates) (s : Cursor) (q : Phrase) :
    (feed mode p s q).pending.now = fast s.pending.now q := by
  rw [feed]
  let live := fast s.pending.now q
  split
  next stop =>
    have law : ∀ a : Fin 24, (shape a == Cache.empty) → shape a = Cache.empty := by decide +kernel
    have eq := law live.allowed.rank (by rw [shape_rank];exact stop)
    rw [shape_rank] at eq
    exact congrArg (Live.mk live.base) eq.symm
  next => rfl

theorem count (mode : Config) (p : Rates) (s : Cursor) (q : Phrase) :
    (feed mode p s q).pending.frames.length =
      if (fast s.pending.now q).allowed == Cache.empty then 0 else s.pending.frames.length+1 := by
  change _ = if (s.pending.add q).ready then _ else _
  rw [feed];split <;> rfl

theorem cleared (s : Shape) : ((s.tick false).tick false).tick false = Cache.empty := by
  have all : ∀ i : Fin 24,
      ((((shape i).tick false).tick false).tick false) = Cache.empty := by decide +kernel
  simpa only [shape_rank] using all s.rank

theorem three (mode : Config) (p : Rates) (s : Cursor) (a b c : Nat)
    (x y z : Bytes) (n m k : Nat) (first : a ≠ s.pending.now.base.last)
    (second : b ≠ a) (third : c ≠ b) :
    let u := feed mode p s (.back x a n)
    let v := feed mode p u (.back y b m)
    (feed mode p v (.back z c k)).pending.frames.length = 0 := by
  have law : (Cache.empty == Cache.empty) = true := rfl
  simp [count,act,fast_eq,Live.next,move,first,second,third,cleared,law]

theorem always_open (s : Shape) : (s.tick true == Cache.empty) = false := by
  have all : ∀ i : Fin 24, (shape i).tick true != Cache.empty := by decide +kernel
  have diff := all s.rank
  simpa [bne,shape_rank] using diff

theorem worst (mode : Config) (p : Rates) (r : Recent) (n : Nat) :
    ((List.replicate n (Phrase.back [] r.last 2)).foldl (feed mode p) (Cursor.start r)).pending.frames.length = n := by
  have any (s : Cursor) (m : Nat) (last : s.pending.now.base.last = r.last) :
      ((List.replicate m (Phrase.back [] r.last 2)).foldl (feed mode p) s).pending.frames.length =
        s.pending.frames.length+m := by
    induction m generalizing s with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ,List.foldl_cons,ih]
      · simp only [count,fast_eq,Live.next,last,decide_eq_true,always_open,Bool.false_eq_true,↓reduceIte]
        omega
      · simp [act,fast_eq,Live.next,move,last]
  exact (any (Cursor.start r) n rfl).trans (Nat.zero_add n)

end RCompress.Brotli.Encode.Optimal
