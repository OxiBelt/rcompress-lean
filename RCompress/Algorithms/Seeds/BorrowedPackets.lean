import RCompress.Algorithms.Seeds.BorrowedFlush

namespace RCompress.LZ.Seed

abbrev Reply := Except Fault (List Bytes × Ring × Nat)

def segments (e : Tape.Engine) (p : Limits) (r : Ring) (k : Nat) :
    List (List Token) → Reply
  | [] => .ok ([],r,k)
  | ts :: rest =>
    match Tape.run e p (startTape r) k ts with
    | .error f => .error f
    | .ok (t,next) =>
      match segments e p (t.drain p.window).base next rest with
      | .error f => .error f
      | .ok (ys,last,left) => .ok (t.out.toList :: ys,last,left)

def view : Reply → Except Fault (Bytes × State)
  | .error f => .error f
  | .ok (chunks,r,k) => .ok (chunks.flatten,⟨r.retained,k⟩)

variable {e : Tape.Engine} {p : Limits} {r : Ring} {h : Bytes}

theorem segmentsEq (cap : Capable e) (ok : r.Growing p.window h) (k : Nat)
    (chunks : List (List Token)) :
    view (segments e p r k chunks) = feed p (start p h k) chunks.flatten := by
  induction chunks generalizing r h k with
  | nil => simp [segments,view,retainedEq ok,feed,start]
  | cons ts rest ih =>
    rw [segments,result (beginOK ok) cap,List.flatten_cons,feed_append]
    cases step : feed p (start p h k) ts with
    | error => rfl
    | ok z =>
      obtain ⟨x,state⟩ := z
      obtain ⟨_,_,rfl⟩ := feed_iff.mp step
      rw [chain,Tape.project]
      dsimp only
      rw [← ih (keep ok x).1 (k-x.length),show (start p (h++x) (k-x.length)).left = k-x.length from rfl]
      cases segments e p (((startTape r).append x).drain p.window).base (k-x.length) rest with
      | error => rfl
      | ok z =>
        obtain ⟨ys,last,left⟩ := z
        simp [view,startTape,Tape.append]

end RCompress.LZ.Seed
