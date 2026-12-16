import RCompress.Formats.Deflate.Learned.LearnedBitmap

namespace RCompress.Deflate.Learned.Quote
open LZ Wave Wave.Joint

variable (r : Request) (rate : Token → Nat)

theorem silent {q : Index} (zero : q.marks = 0) {i : Nat}
    (inside : i < r.work.restricted.input.size) : row r rate i q = [] := by
  rw [row,ite_eq_left inside]
  have empty : ∀ t, hinted q.live rate r.width r.work.cap i
      (fun j => q.rows.read [] (j-i)) t = [] := by
    intro t
    simp [hinted,Local.Marked.live,zero]
  rw [List.flatMap_eq_nil_iff.mpr (fun t _ => empty t)]
  rfl

theorem absorbing {d : Nat} (input : 0 < r.work.restricted.input.size) (pos : 0 < d) (zero : (scan r rate d).marks = 0)
    (k : Nat) : (scan r rate (d+k)).marks = 0 := by
  induction k with
  | zero => exact zero
  | succ k ih =>
    rw [Nat.add_succ,scan]
    simp only [Local.Marked.push,silent r rate ih (i := r.work.restricted.input.size-(d+k))
      (by omega),ih]
    simp [Local.Marked.bit]

/-- Start with the suffix after the last byte. Count rows actually expanded. -/
def walk : Nat → Index → List (Row Unit Unit) × Nat
  | 0,q => if q.marks = 0 then ([],0) else (row r rate r.history.length q,1)
  | n+1,q =>
    if q.marks = 0 then ([],0) else
      let v := row r rate (r.history.length+(n+1)) q
      let result := walk n (q.push v)
      (result.1,result.2+1)

theorem work (n : Nat) (q : Index) : (walk r rate n q).2 ≤ n+1 := by
  induction n generalizing q with
  | zero => simp only [walk];split <;> simp
  | succ n ih =>
    rw [walk]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

theorem stops (d n : Nat) (pos : 0 < d) (len : d+n = r.source.length) :
    (walk r rate n (scan r rate d)).1 =
      row r rate r.history.length (scan r rate r.source.length) := by
  have eq : r.work.restricted.input.size = r.history.length+r.source.length := by
    simp [Work.restricted,HistoryGraph.clip,Graph.indexed,Work.input,JointFixed.Request.work]
  have halt : ∀ j k, 0 < j → j+k = r.source.length → (scan r rate j).marks = 0 →
      row r rate r.history.length (scan r rate r.source.length) = [] := by
    intro j k positive total empty
    apply silent r rate _ (by omega)
    rw [← total]
    exact absorbing r rate (by omega) positive empty k
  induction n generalizing d with
  | zero =>
    rw [walk]
    split
    next empty => exact (halt d 0 pos len empty).symm
    next => rw [show r.source.length = d by omega]
  | succ n ih =>
    rw [walk]
    split
    next empty => exact (halt d (n+1) pos len empty).symm
    next =>
      have go := ih (d+1) (by omega) (by omega)
      rw [scan,show r.work.restricted.input.size-d = r.history.length+(n+1) by omega] at go
      exact go

def check (b : Model) (k : Layout) (r : Request) :=
  let rate := reader b k
  let out := match r.source.length with
    | 0 => (row r rate r.history.length (scan r rate 0),0)
    | n+1 => walk r rate n (scan r rate 1)
  (Joint.finish (Flat.tariff rate b.fixed) out.1,out.2)

theorem result (b : Model) (k : Layout) :
    (check b k r).1 = masked b k r ∧ (check b k r).2 ≤ r.source.length := by
  simp only [check,masked]
  cases eq : r.source.length with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ n =>
    have h := stops r (reader b k) 1 n (by decide) (by omega)
    rw [eq] at h
    exact ⟨congrArg _ h,work ..⟩

end RCompress.Deflate.Learned.Quote
