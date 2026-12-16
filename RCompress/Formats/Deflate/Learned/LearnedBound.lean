import RCompress.Formats.Deflate.Learned.LearnedTerminal

namespace RCompress.Deflate.Learned.Reach
open LZ Wave Wave.Joint

structure Plan where
  request : Request
  rate : Token → Nat
  support : Nat
  window : Nat
  fixed : Nat

def plan (b : Model) (k : Quote.Layout) (r : Request) : Plan :=
  ⟨r,Quote.reader b k,mask b r.work.cap,slots b r,b.fixed⟩

def Plan.advance (p : Plan) (d : Nat) (q : Quote.Index) :=
  next p.request p.rate p.support (p.request.work.restricted.input.size-d) q

def Plan.first (p : Plan) :=
  let q : Quote.Index := .init p.window
  q.push (p.advance 0 q)

def Plan.last (p : Plan) : Nat → Quote.Index → List (Row Unit Unit) × Nat
  | 0,q => if q.marks = 0 then ([],0) else (p.advance p.request.source.length q,1)
  | n+1,q =>
    if q.marks = 0 then ([],0) else
      let v := p.advance (p.request.source.length-(n+1)) q
      let result := p.last n (q.push v)
      (result.1,result.2+1)

def Plan.run (p : Plan) :=
  let out := match p.request.source.length with
    | 0 => (p.advance 0 (.init p.window),0)
    | n+1 => p.last n p.first
  (Joint.finish (Flat.tariff p.rate p.fixed) out.1,out.2)

variable {b : Model} {k : Quote.Layout} {r : Request} {d : Nat} {q : Quote.Index}

theorem Represents.first (b : Model) (k : Quote.Layout) (r : Request) :
    Represents b k r 1 (plan b k r).first :=
  (start b k r).update (Nat.zero_le _)

theorem dead (pos : 0 < d)
    (room : d ≤ r.source.length) (zero : q.marks = 0) :
    (plan b k r).advance d q = [] := by
  have sz : r.work.restricted.input.size = r.history.length+r.source.length := by
    simp [Work.restricted,HistoryGraph.clip,Graph.indexed,Work.input,JointFixed.Request.work]
  change next r (Quote.reader b k) (mask b r.work.cap) (r.work.restricted.input.size-d) q = []
  rw [equivalent]
  exact Quote.silent r _ zero (by omega)

theorem Represents.gone (h : Represents b k r d q) (pos : 0 < d) (zero : q.marks = 0)
    (n : Nat) (len : d+n = r.source.length) :
    trace r (Quote.reader b k) (r.source.length+1) = [] := by
  induction n generalizing d q with
  | zero =>
    have room : d ≤ r.source.length := by omega
    have eq : trace r (Quote.reader b k) (d+1) = [] :=
      (h.eval room).symm.trans (dead (b := b) (k := k) pos room zero)
    rwa [show r.source.length = d by omega]
  | succ n ih =>
    have room : d ≤ r.source.length := by omega
    have dead := dead (b := b) (k := k) pos room zero
    have live := h.update room
    change Represents b k r (d+1) (q.push ((plan b k r).advance d q)) at live
    rw [dead] at live
    exact ih live (by omega) (by simp [Local.Marked.push,Local.Marked.bit,zero]) (by omega)

theorem Represents.correct (h : Represents b k r d q) (pos : 0 < d)
    (n : Nat) (len : d+n = r.source.length) :
    ((plan b k r).last n q).1 = trace r (Quote.reader b k) (r.source.length+1) ∧
    ((plan b k r).last n q).2 ≤ n+1 := by
  induction n generalizing d q with
  | zero =>
    rw [Plan.last]
    split
    next zero => exact ⟨(h.gone pos zero 0 len).symm,Nat.zero_le _⟩
    next =>
      have eq : d = r.source.length := by omega
      subst d
      exact ⟨h.eval (Nat.le_refl _),Nat.le_refl _⟩
  | succ n ih =>
    rw [Plan.last]
    split
    next zero => exact ⟨(h.gone pos zero (n+1) len).symm,Nat.zero_le _⟩
    next =>
      have sub : (plan b k r).request.source.length-(n+1) = d := by simp [plan];omega
      rw [sub]
      have res := ih (h.update (by omega)) (by omega) (by omega)
      exact ⟨res.1,Nat.succ_le_succ res.2⟩

theorem result (b : Model) (k : Quote.Layout) (r : Request) :
    (plan b k r).run.1 = Quote.masked b k r ∧ (plan b k r).run.2 ≤ r.source.length := by
  let p := plan b k r
  let endAt := trace r (Quote.reader b k) (r.source.length+1)
  have final : Quote.masked b k r = Joint.finish (Flat.tariff p.rate p.fixed) endAt := by
    have sz : r.work.restricted.input.size = r.history.length+r.source.length := by
      simp [Work.restricted,HistoryGraph.clip,Graph.indexed,Work.input,JointFixed.Request.work]
    simp only [Quote.masked,endAt,trace,Nat.add_sub_cancel,sz]
    rfl
  rw [Plan.run,final]
  cases eq : (plan b k r).request.source.length with
  | zero =>
    have zero : r.source.length = 0 := eq
    have ok := (Represents.start b k r).eval (Nat.zero_le _)
    have endEq : p.advance 0 (.init p.window) = endAt := by
      unfold endAt
      rw [zero]
      exact ok
    exact ⟨congrArg (Joint.finish (Flat.tariff p.rate p.fixed)) endEq,Nat.zero_le _⟩
  | succ n =>
    have len : r.source.length = n+1 := eq
    have res := (Represents.first b k r).correct (by decide) n (by omega)
    exact ⟨congrArg (Joint.finish (Flat.tariff p.rate p.fixed)) res.1,by rw [len];exact res.2⟩

end RCompress.Deflate.Learned.Reach
