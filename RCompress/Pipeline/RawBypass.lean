import RCompress.Pipeline.RawInterior

namespace RCompress.Brotli.Rolling
open Wire

def jump : State → State
  | .payload e b f _ => close e b f
  | u => u

def consume (u : State) (xs : Bytes) := jump (shrink u (xs.take (left u)))

variable {u v : State} {xs : Bytes} {limit : Nat} {bs r : Bits}

theorem whole (on : aligned u) (enough : left u ≤ xs.length) :
    read u (unpack xs) = some (consume u xs,unpack (xs.drop (left u))) ∧
    (consume u xs).demand ≤ u.demand ∧ (consume u xs).rank < u.rank := by
  have word (n : Nat) (ok : n ≤ xs.length) :
      (alignedLiteral (8-(unpack xs).length%8) n).run (unpack xs) =
      some (xs.take n,unpack (xs.drop n)) := by
    have h := Raw.aligned (pad := []) n xs (by decide)
    rw [ite_eq_left ⟨rfl,ok⟩] at h;exact h
  cases u with
  | payload e b last kind =>
    cases kind with
    | coded | done => contradiction
    | raw n =>
      simp only [left] at enough
      rw [read,word _ enough]
      cases last <;>
        simp [consume,shrink,jump,close,State.demand,State.rank,left,Bank.add,Bank.size,
          Header.size,LZ.Tape.out_size] <;> omega
    | metadata n =>
      simp only [left] at enough
      rw [read,word _ enough]
      cases last <;> simp [consume,shrink,jump,close,State.demand,State.rank,left,Header.size]
  | _ => contradiction

theorem acceptedStep (live : Working u) (hit : read u bs = some (v,r)) (credit : v.demand ≤ limit)
    (adv : progress u v bs r) :
    pump limit u bs live = pump limit v r (live.transfer hit) := by
  rw [pump]
  split
  next miss => rw [hit] at miss;contradiction
  next got =>
    rw [hit] at got
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj got)
    rw [dite_eq_left ⟨credit,adv⟩]

/-- Bypass bit expansion also for the end of a raw or metadata
    block. Only the suffix following this block needs the bit parser. -/
def Cursor.eager (c : Cursor) (k : Nat) (xs : Bytes) : Option Cursor :=
  if use : aligned c.state ∧ c.suffix = [] ∧ c.state.demand ≤ k then
    if enough : left c.state ≤ xs.length then
      let next := consume c.state xs
      clip (execute k next (unpack (xs.drop (left c.state)))
        (c.live.transfer (whole use.1 enough).1))
    else some ⟨shrink c.state xs,[],resized c.live xs⟩
  else c.chunk k xs

theorem eager_eq (c : Cursor) (k : Nat) (xs : Bytes) : c.eager k xs = c.chunk k xs := by
  rw [Cursor.eager]
  split
  next use =>
    split
    next enough =>
      obtain ⟨step,credit,rank⟩ := whole use.1 enough
      have move : progress c.state (consume c.state xs) (unpack xs)
          (unpack (xs.drop (left c.state))) := by simp [progress,rank]
      rw [Cursor.chunk,← optimized,Cursor.receive,use.2.1,List.nil_append,
        acceptedStep c.live step (Nat.le_trans credit use.2.2) move]
      exact congrArg clip (executed ..)
    next early =>
      rw [← interior_eq,Cursor.interior,ite_eq_left (by simp [use.2.1, Nat.lt_of_not_ge early])]
  next => rfl

end RCompress.Brotli.Rolling
