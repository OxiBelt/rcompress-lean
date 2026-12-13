import RCompress.Spec.MicroPhase

namespace RCompress.Brotli.Micro
open Wire Rolling

inductive Signal where
  | stop (u : Node) (rest : Bits)
  | bad
  | move (u : Node) (rest : Bits)
  | emit (data : Bundle) (after : Unit → Node) (rest : Bits)

def Quiet (k : Nat) (bs : Bits) : View → Prop
  | .outer s => Resume.Settled k ⟨s,bs⟩
  | .inner t h => t.outcome k h bs = none

structure Same (k : Nat) (sent : Bytes) (f : Bytes → Option Bytes) (u : Node) (r : Bits) : Prop where
  known : ∃ v, Sim k sent u v ∧ f = Future k v r

def Correct (k q : Nat) (sent : Bytes) (f : Bytes → Option Bytes) (prior : Score) :
    Signal → Prop
  | .stop u r => ∃ v, Sim k sent u v ∧ f = Future k v r ∧ Quiet k r v
  | .bad => ∀ xs, f xs = none
  | .move u r => Same k sent f u r ∧ Drops (score k u r) prior
  | .emit data after r =>
    Same k (sent++data.bytes) f (after ()) r ∧ Drops (score k (after ()) r) prior ∧ q ≤ data.size

def kick (q : Nat) (u : Node) (r : Bits) :=
  if q ≤ u.out.size then .emit ⟨u.out,.plain []⟩ (fun _ => u.drain) r
  else Signal.move u r

def shipment (x : Request) (r : Bits) : Signal :=
  let b := x.stable
  .emit ⟨x.before.tape.out,generate x.env b x.effect⟩
    (fun _ => .outer (Quota.continuation b x.env x.last x.tables x.cats x.left x.effect ())) r

variable {k q : Nat} {sent : Bytes} {f : Bytes → Option Bytes} {prior : Score}
  {u : Node} {v : View} {r : Bits}

theorem proceed (ready : Sim k sent u v) (eq : f = Future k v r) (small : Drops (score k u r) prior)
    (q : Nat) : Correct k q sent f prior (kick q u r) := by
  rw [kick];split
  next enough =>
    refine ⟨⟨v,?_,eq⟩,?_,enough⟩
    · simpa only [Bundle.bytes,Source.bytes,Source.size,Source.slice,List.length_nil,List.drop_zero,List.take_zero,
        List.append_nil] using ready.drain
    · exact (ready.score r).symm ▸ small
  next => exact ⟨⟨v,ready,eq⟩,small⟩

theorem posted {x : Request} {s : Resume.Stage} (valid : x.Valid sent)
    (rel : Rel sent x.immediate s) (cap : s.demand ≤ k) (eq : f = Future k (.outer s) r)
    (small : Drops (score k (.outer x.immediate) r) prior) (enough : q ≤ x.bundle.size) :
    Correct k q sent f prior (shipment x r) := by
  have next := valid.endState rel
  refine ⟨⟨.outer s,.outer next cap,eq⟩,?_,enough⟩
  change Drops (score k (.outer x.closed) r) _
  simpa only [score,Node.phase,Node.stored,rel.size,next.size,rel.rank,next.rank] using small

end RCompress.Brotli.Micro
