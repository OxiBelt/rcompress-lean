import RCompress.Pipeline.OutputEvent

namespace RCompress.Brotli.Rolling.Quota
open Wire

structure Offer where
  data : Bundle
  rest : Bits
  next : Unit → State
  live : Working (next ())

def Offer.resume (p : Offer) : Cursor := ⟨p.next (),p.rest,p.live⟩

def cut (v : State) (r : Bits) (live : Working v) : Offer :=
  ⟨⟨v.pending,.plain []⟩,r,fun _ => v.drain,live.drain⟩

def continuation (bank : Bank) (e : Environment) (last : Bool) (books : Coding)
    (cats : Categories) (remaining : Nat) (effect : Resume.Effect) (_ : Unit) :=
  State.body e (bank.seal e effect) last books cats remaining

/-- Compute the drained bank once. The closure for resumption
    needs the bank, and can release the prefix array. -/
def defer (x : Request) (r : Bits) (live : Working x.closed) : Offer :=
  let b := x.stable
  ⟨⟨x.before.tape.out,generate x.env b x.effect⟩,r,
    continuation b x.env x.last x.tables x.cats x.left x.effect,live⟩

variable {k q : Nat} {u v : State} {bs r : Bits} {x : Request} {z : Next}
  {s : Resume.Stage} {sent : Bytes}

theorem pending (hit : event k q u bs = .pending z) : advance k u bs = z := by
  rw [← faithful k q,hit];rfl

theorem ordered (hit : event k q u bs = .send x r) : advance k u bs = .more x.immediate r := by
  rw [← faithful k q,hit];rfl

theorem ready (ok : Rel sent u s) (hit : event k q u bs = .send x r) :
    x.Valid sent ∧ q ≤ x.bundle.size := by
  have valid := safe ok k q bs
  rw [hit] at valid;exact valid

theorem closed (live : Working u) (hit : event k q u bs = .send x r) : Working x.closed := by
  obtain ⟨a,b,rel⟩ := live
  have step := (progressing (u := u) ⟨a,b,rel⟩ (ordered hit)).1
  obtain ⟨_,_,next⟩ := simulates rel step
  exact ⟨_,_,(ready rel hit).1.endState next⟩

inductive Reply where
  | wait (c : Cursor)
  | output (o : Offer)

def drive (k q : Nat) (u : State) (bs : Bits) (live : Working u) : Reply :=
  match hit : event k q u bs with
  | .send x r => .output (defer x r (closed live hit))
  | .pending (.pause v r) => .wait ⟨v,r,stays live (pending hit)⟩
  | .pending (.more v r) =>
    if q ≤ v.pending.size then .output (cut v r (goes live (pending hit)))
    else drive k q v r (goes live (pending hit))
termination_by (k-u.stored.size+bs.length,u.rank)
decreasing_by exact decrease live (pending hit)

end RCompress.Brotli.Rolling.Quota
