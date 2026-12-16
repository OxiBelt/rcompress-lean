import RCompress.Formats.Deflate.Learned.LearnedLast

namespace RCompress.Deflate.Learned.Reach
open LZ Wave Wave.Joint Wave.Local.Skip

structure Report where
  root : List (Row Unit Unit)
  rows : Nat
  blanks : Nat
  jumps : Nat
  calls : Nat
  deriving Repr, BEq

def Report.step (j : Nat) (z : Report) : Report :=
  ⟨z.root,z.rows+1,z.blanks+j,z.jumps+(if j = 0 then 0 else 1),z.calls+1⟩

def Report.none : Report := ⟨[],0,0,0,0⟩

def Plan.sweep (p : Plan) (s : Policy p.support) : Nat → Nat → State → Report
  | 0,_,_ => Report.none
  | fuel+1,d,q =>
    let j := p.gap s d q
    let i := d+j
    if p.request.source.length < i then ⟨[],0,j,1,1⟩
    else
      let h := if j = 0 then q else q.blank j
      let v := p.build i h
      if i = p.request.source.length then Report.step j {Report.none with root := v}
      else Report.step j (p.sweep s fuel (i+1) (h.put i v))

def Report.Exact (z : Report) (root : List (Row Unit Unit)) (n : Nat) :=
  z.root = root ∧ z.rows+z.blanks = n ∧ z.jumps ≤ z.blanks ∧
    z.jumps ≤ z.calls ∧ z.rows ≤ z.calls ∧ z.calls ≤ n ∧ z.calls ≤ z.rows+1

theorem Report.next {z : Report} {v : List (Row Unit Unit)} {n : Nat}
    (ok : z.Exact v n) (j : Nat) : (step j z).Exact v (n+j+1) := by
  simp only [step,Exact] at *
  split <;> exact ⟨ok.1,by omega,by omega,by omega,by omega,by omega,by omega⟩

variable {b : Model} {k : Quote.Layout} {r : Request} {d : Nat} {q : State}

theorem Tracks.moved (h : Tracks b k r d q) (s : Policy (mask b r.work.cap)) :
    let j := (plan b k r).gap s d q
    Tracks b k r (d+j) (if j = 0 then q else q.blank j) := by
  have res := h.after s
  dsimp only at res ⊢
  split
  next no =>
    rw [no] at res ⊢
    rw [q.nil (by rw [h.size];exact h.space)] at res
    exact res
  next => exact res

theorem Tracks.correct (h : Tracks b k r d q) (s : Policy (mask b r.work.cap))
    (valid : d ≤ r.source.length) {fuel : Nat} (enough : r.source.length < d+fuel) :
    ((plan b k r).sweep s fuel d q).Exact
      (trace r (Quote.reader b k) (r.source.length+1)) (r.source.length+1-d) := by
  induction fuel generalizing d q with
  | zero => omega
  | succ fuel ih =>
    let p := plan b k r
    let j := p.gap s d q
    let i := d+j
    have bound : j ≤ r.source.length+1-d := (p.safe s d q).1
    change (p.sweep (show Policy p.support from s) (fuel+1) d q).Exact _ _
    unfold Plan.sweep
    dsimp only
    split
    next stop =>
      change r.source.length < d+j at stop
      have gone := h.done s valid stop
      change (Report.mk [] 0 j 1 1).Exact _ _
      simp [Report.Exact,gone]
      all_goals omega
    next more =>
      change ¬r.source.length < i at more
      have ready := h.moved s
      have yes : i ≤ r.source.length := by omega
      split
      next last =>
        change i = r.source.length at last
        have root := ready.row yes
        rw [show d+(plan b k r).gap s d q = r.source.length from last] at root
        have eq : r.source.length+1-d = 0+j+1 := by omega
        rw [eq]
        apply Report.next
        simp only [Report.Exact,Report.none]
        rw [show d+(plan b k r).gap s d q = r.source.length from last]
        exact ⟨root,by decide,by decide,by decide,by decide,by decide,by decide⟩
      next cont =>
        change i ≠ r.source.length at cont
        have step := ready.push yes
        have result := ih step (by change i+1 ≤ _;omega) (by change _ < i+1+_;omega)
        have eq : r.source.length+1-d = r.source.length+1-(i+1)+j+1 := by omega
        rw [eq]
        exact Report.next result j

end RCompress.Deflate.Learned.Reach
