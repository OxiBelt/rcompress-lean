import RCompress.Pipeline.Port

namespace RCompress.LZ.Flow
open Wire

structure Chunk where
  input : Bytes
  width : Nat := 8
  engine : Tape.Engine := Tape.splitEngine

variable {σ : Type}

def receive (m : Machine σ Token) (p : Limits) (s : Port σ Ring) :
    List Chunk → Reply σ Ring
  | [] => .more [] s
  | c::cs =>
    match packet m c.engine p c.width s c.input with
    | .error why => .error why
    | .done out k tail => .done out k (tail++cs.flatMap Chunk.input)
    | .more out next => (receive m p next cs).prepend out

variable {m : Machine σ Token} {p : Limits} {s : Port σ Ring} {h : Bytes}

theorem empty_packet (ok : Live m p s h) (e : Tape.Engine) (width : Nat) :
    (packet m e p width s []).observe = (Reply.more [] s).observe := by
  rw [stored ok,empty _ _ ok.ready]
  have same : Machine.store s.context.cursor = s.mark := by
    simp [Port.context,Machine.Packed.cursor,Machine.store,ok.valid.repr]
  have history : s.context.tape.release.base.retained = s.history.retained := by
    rw [ok.tape.retain,ok.prior.retained]
  simp only [close,Reply.observe,Context.save,same,history]
  rfl

theorem invariant (ok : Live m p s h) (chunks : List Chunk) (e : Tape.Engine) (width : Nat) :
    (receive m p s chunks).observe =
      (packet m e p width s (chunks.flatMap Chunk.input)).observe := by
  induction chunks generalizing s h with
  | nil => exact (empty_packet ok ..).symm
  | cons c cs ih =>
    rw [receive,List.flatMap_cons]
    have common (xs : Bytes) : packet m e p width s xs = packet m c.engine p c.width s xs := by
      rw [stored ok,stored ok,change_engine ok e c.engine]
    rw [common,two ok c.engine e c.width width]
    cases hit : packet m c.engine p c.width s c.input with
    | error | done => rfl
    | more out next =>
      dsimp only [compose]
      rw [observe_prepend,observe_prepend,ih (next_live ok hit).1]

end RCompress.LZ.Flow
