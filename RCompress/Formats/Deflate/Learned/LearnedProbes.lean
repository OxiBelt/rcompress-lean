import RCompress.Formats.Deflate.Learned.LearnedRing

namespace RCompress.Deflate.Learned.Quote
open LZ Wave Wave.Joint

def live (i : Nat) (fetch : Lookup Unit Unit) (t : Token) :=
  !(fetch (i+t.size)).isEmpty

/-- The hint is a bit per suffix length, shared by all distances of that length. -/
def hinted (hint : Nat → Bool) (rate : Token → Nat) (w cap i : Nat)
    (fetch : Lookup Unit Unit) (t : Token) :=
  if hint t.size then offer rate w cap i fetch t else []

theorem same_hint {i : Nat} {hint : Nat → Bool} {fetch : Lookup Unit Unit} {t : Token}
    (ok : hint t.size = live i fetch t) (rate : Token → Nat) (w cap : Nat) :
    hinted hint rate w cap i fetch t = offer rate w cap i fetch t := by
  rw [hinted,ok,live]
  cases h : fetch (i+t.size) with
  | nil => simp [offer,h]
  | cons => rfl

def tested (cap i : Nat) (fetch : Lookup Unit Unit) (ts : List Token) :=
  ((ts.filter (Joint.fits cap)).filter (live i fetch)).length

theorem bounds (cap i : Nat) (fetch : Lookup Unit Unit) (ts : List Token) :
    tested cap i fetch ts ≤ (ts.filter (Joint.fits cap)).length ∧
    tested cap i fetch ts ≤ Gate.visits cap i fetch ts := by
  refine ⟨List.length_filter_le ..,?_⟩
  unfold tested Gate.visits
  generalize ts.filter (Joint.fits cap) = xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons t xs ih =>
    cases h : fetch (i+t.size) <;>
      simp only [List.filter_cons,live,h,List.map_cons,List.sum_cons,List.length_cons,
        List.isEmpty_cons,List.isEmpty_nil,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        ite_false,ite_true] at * <;> omega

def loaded (rate : Token → Nat) (cap i : Nat) (fetch : Lookup Unit Unit) (ts : List Token) :=
  ((ts.filter (Joint.fits cap)).filter (fun t => live i fetch t && 0 < rate t)).length

theorem sparse_reads (rate : Token → Nat) (cap i : Nat) (fetch : Lookup Unit Unit)
    (ts : List Token) :
    loaded rate cap i fetch ts ≤ tested cap i fetch ts ∧
    loaded rate cap i fetch ts ≤
      ((ts.filter (Joint.fits cap)).filter (fun t => 0 < rate t)).length := by
  unfold loaded tested
  constructor
  · simp only [Bool.and_comm (live _ _ _)]
    rw [← List.filter_filter]
    exact List.length_filter_le ..
  · rw [← List.filter_filter]
    exact List.length_filter_le ..

end RCompress.Deflate.Learned.Quote
