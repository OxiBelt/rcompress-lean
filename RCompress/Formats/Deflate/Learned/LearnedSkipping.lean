import RCompress.Formats.Deflate.Learned.LearnedBound
import RCompress.Algorithms.Waves.ExactJump
import RCompress.Algorithms.Waves.SparseHistory

namespace RCompress.Deflate.Learned.Reach
open LZ Wave Wave.Joint Wave.Local.Skip

abbrev State := Cache (Row Unit Unit)

def expand (r : Request) (rate : Token → Nat) (d : Nat) (q : State) :=
  let i := r.work.restricted.input.size-d
  if i < r.work.restricted.input.size then
    (Row.order Unit Unit).prune ((r.work.restricted.edges i).flatMap
      (Quote.hinted q.live rate r.width r.work.cap i (fun j => q.raw d (j-i))))
  else [Row.empty (Flat.tariff rate 0)]

def Plan.build (p : Plan) := expand p.request p.rate

def Tracks (b : Model) (k : Quote.Layout) (r : Request) (d : Nat) (q : State) :=
  q.Holds (slots b r) d (trace r (Quote.reader b k))

variable {b : Model} {k : Quote.Layout} {r : Request} {d : Nat} {q : State}

theorem Tracks.init (b : Model) (k : Quote.Layout) (r : Request) :
    Tracks b k r 0 (Cache.init (slots b r)) := Cache.initial ..

theorem fetch (q : State) (d i : Nat) (t : Token) (rate : Token → Nat) (w cap : Nat) :
    Quote.hinted q.live rate w cap i (fun j => q.raw d (j-i)) t =
    Quote.offer rate w cap i (fun j => q.read d (j-i)) t := by
  cases h : q.live t.size <;>
    simp [Quote.hinted,Quote.offer,Nat.add_sub_cancel_left,Cache.read,h]

theorem Tracks.row (h : Tracks b k r d q) (valid : d ≤ r.source.length) :
    (plan b k r).build d q = trace r (Quote.reader b k) (d+1) := by
  let rate := Quote.reader b k
  let i := r.work.restricted.input.size-d
  let old := Quote.scan r rate d
  have sz : r.work.restricted.input.size = r.history.length+r.source.length := by
    simp [Work.restricted,HistoryGraph.clip,Graph.indexed,Work.input,JointFixed.Request.work]
  have after : r.history.length ≤ i := by omega
  change (plan b k r).build d q = Quote.row r rate i old
  rw [Quote.row_eq r rate after (Quote.shape r rate d)]
  change expand r rate d q = Quote.push r rate i old.rows
  simp only [expand,Quote.push,i]
  split
  · congr 1
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro t mem
    rw [fetch]
    by_cases active : b.enabled t
    · have ⟨pos,inc⟩ := needed after mem active
      have bound := (edgeBounds mem).2.1
      have seen : t.size ≤ d := by omega
      have wide := Nat.le_trans inc (room b r)
      have reads : q.read d t.size = old.rows.read [] t.size :=
        (h.read _ pos inc seen).trans ((reference r rate d).fetch _ pos wide seen []).symm
      simp only [Quote.offer,Nat.add_sub_cancel_left,reads]
    · simp [Quote.offer,rate,mt (Quote.enabled b k (Quote.edge mem)).mp active]
  · rfl

theorem Tracks.push (h : Tracks b k r d q) (valid : d ≤ r.source.length) :
    Tracks b k r (d+1) (q.put d ((plan b k r).build d q)) :=
  Cache.Holds.push h (h.row valid)

theorem disjoint (pos : 0 < d) (valid : d ≤ r.source.length)
    (none : mask b r.work.cap &&& q.marks = 0) :
    (plan b k r).build d q = [] := by
  have sz : r.work.restricted.input.size = r.history.length+r.source.length := by
    simp [Work.restricted,HistoryGraph.clip,Graph.indexed,Work.input,JointFixed.Request.work]
  let i := r.work.restricted.input.size-d
  change expand r (Quote.reader b k) d q = []
  rw [expand,ite_eq_left (show i < r.work.restricted.input.size by omega)]
  have gone : ∀ t ∈ r.work.restricted.edges i, Quote.hinted q.live (Quote.reader b k)
      r.width r.work.cap i (fun j => q.raw d (j-i)) t = [] := by
    intro t hit
    by_cases yes : b.enabled t
    · have dead : ¬q.live t.size := fun live =>
        ((clash b r.work.cap q.marks).mpr ⟨_,possible b hit yes,live⟩) none
      rw [Quote.hinted,ite_eq_right dead]
    · exact zero yes (Quote.edge hit) _ _ _ _ _ _
  rw [List.flatMap_eq_nil_iff.mpr gone]
  rfl

theorem Tracks.skip (h : Tracks b k r d q) (pos : 0 < d) {j : Nat}
    (len : d+j ≤ r.source.length+1) (ok : Clear (mask b r.work.cap) q.marks j) :
    Tracks b k r (d+j) (q.blank j) := by
  induction j with
  | zero =>
    rw [q.nil (by rw [h.size];exact h.space)]
    exact h
  | succ j ih =>
    have yes := ih (by omega) (Wave.Local.Skip.shorter ok (Nat.le_succ _))
    have step := yes.push (by omega)
    rw [disjoint (by omega) (by omega) (q.cleared ok (by omega)),← Cache.succ] at step
    exact step

end RCompress.Deflate.Learned.Reach
