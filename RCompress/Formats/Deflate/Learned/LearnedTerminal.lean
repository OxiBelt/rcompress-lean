import RCompress.Formats.Deflate.Learned.LearnedExpiry

namespace RCompress.Deflate.Learned.Reach
open LZ Wave Wave.Joint

def trace (r : Request) (rate : Token → Nat) (d : Nat) :=
  Quote.row r rate (r.work.restricted.input.size-(d-1)) (Quote.scan r rate (d-1))

theorem reference (r : Request) (rate : Token → Nat) (d : Nat) :
    (Quote.scan r rate d).rows.Holds (Quote.horizon r) d (trace r rate) := by
  induction d with
  | zero => exact Local.Recent.empty ..
  | succ d ih => exact Local.Recent.append ih

structure Represents (b : Model) (k : Quote.Layout) (r : Request) (d : Nat)
    (q : Quote.Index) : Prop where
  shape : q.Valid (slots b r)
  rows : q.rows.Holds (slots b r) d (trace r (Quote.reader b k))

variable {b : Model} {k : Quote.Layout} {r : Request} {d : Nat} {q : Quote.Index}

theorem Represents.start (b : Model) (k : Quote.Layout) (r : Request) :
    Represents b k r 0 (Local.Marked.init (slots b r)) :=
  ⟨Local.Marked.start _,Local.Recent.empty ..⟩

theorem Represents.eval (h : Represents b k r d q) (valid : d ≤ r.source.length) :
    next r (Quote.reader b k) (mask b r.work.cap) (r.work.restricted.input.size-d) q =
      trace r (Quote.reader b k) (d+1) := by
  let rate := Quote.reader b k
  let i := r.work.restricted.input.size-d
  let old := Quote.scan r rate d
  have sz : r.work.restricted.input.size = r.history.length+r.source.length := by
    simp [Work.restricted,HistoryGraph.clip,Graph.indexed,Work.input,JointFixed.Request.work]
  have after : r.history.length ≤ i := by omega
  rw [equivalent]
  change Quote.row r rate i q = Quote.row r rate i old
  simp only [Quote.row]
  split
  · congr 1
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro t mem
    by_cases active : b.enabled t
    · have ⟨pos,inc⟩ := needed after mem active
      have bound := (edgeBounds mem).2.1
      have seen : t.size ≤ d := by omega
      have wide := Nat.le_trans inc (room b r)
      have reads : q.rows.read [] t.size = old.rows.read [] t.size :=
        (h.rows.fetch _ pos inc seen []).trans ((reference r rate d).fetch _ pos wide seen []).symm
      have same : q.live t.size = old.live t.size := by
        rw [h.shape.exact _ pos inc,(Quote.shape r rate d).exact _ pos wide]
        rw [reads]
      simp only [Quote.hinted,same,Quote.offer,Nat.add_sub_cancel_left,reads]
    · exact (zero active (Quote.edge mem) k _ _ _ _ _).trans
        (zero active (Quote.edge mem) k _ _ _ _ _).symm
  · rfl

theorem Represents.update (h : Represents b k r d q) (valid : d ≤ r.source.length) :
    Represents b k r (d+1) (q.push
      (next r (Quote.reader b k) (mask b r.work.cap) (r.work.restricted.input.size-d) q)) := by
  rw [h.eval valid]
  exact ⟨Local.Marked.next h.shape _,Local.Recent.append h.rows⟩

end RCompress.Deflate.Learned.Reach
