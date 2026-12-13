import RCompress.Spec.LiteralReference
import RCompress.Pipeline.OutputLink

namespace RCompress.Brotli.Micro
open Wire Rolling

inductive Node where
  | outer (u : State)
  | inner (t : Tail) (b : Bank)

inductive View where
  | outer (s : Resume.Stage)
  | inner (t : Tail) (h : History)

inductive Sim (k : Nat) (sent : Bytes) : Node → View → Prop where
  | outer {u s} : Rel sent u s → s.demand ≤ k → Sim k sent (.outer u) (.outer s)
  | inner {t : Tail} {b : Bank} {h : History} : b.Valid (capacity t.env) sent h →
      h.bytes.size+t.remaining+t.budget ≤ k → Sim k sent (.inner t b) (.inner t h)

def Node.stored : Node → Bank
  | .outer u => u.stored
  | .inner _ b => b

def Node.drain : Node → Node
  | .outer u => .outer u.drain
  | .inner t b => .inner t (b.emit (capacity t.env))

def Node.out (u : Node) := u.stored.tape.out

def Node.phase : Node → Nat × Nat
  | .outer u => (1,u.rank)
  | .inner t _ => (if t.remaining = 0 then 2 else 0,0)

def score (k : Nat) (u : Node) (bs : Bits) :=
  (k-u.stored.size+bs.length,u.phase)

abbrev Score := Nat × Nat × Nat

def Drops (a b : Score) :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) a b

def result (k : Nat) (v : View) (bs : Bits) :=
  match v with
  | .outer s => (Resume.pump k s bs).finish
  | .inner t h => t.outcome k h bs

def Future (k : Nat) (v : View) (bs : Bits) (xs : Bytes) := result k v (bs++unpack xs)

def Ready (k : Nat) (u : Node) := ∃ sent v, Sim k sent u v

variable {k : Nat} {sent : Bytes} {u : Node} {v : View} {bs : Bits}

theorem trans {a b c : Score} (x : Drops a b) (y : Drops b c) : Drops a c := by
  simp only [Drops,Prod.lex_def] at *
  omega

theorem Sim.drain (live : Sim k sent u v) :
    Sim k (sent++u.out.toList) u.drain v := by
  cases live with
  | outer valid ok => exact .outer valid.drain ok
  | inner valid ok => exact .inner valid.emit ok

theorem Sim.size (live : Sim k sent u v) :
    u.stored.size = sent.length+u.out.size ∧ u.stored.size ≤ k := by
  cases live with
  | @outer u s valid ok =>
    have := s.le
    have len := valid.space.2.2
    simp only [Node.stored,Node.out,valid.size]
    unfold State.pending at len;omega
  | inner valid ok =>
    have := valid.1.size.2.2
    simp only [Node.stored,Node.out,valid.size]
    rw [Array.length_toList] at this;omega

theorem Sim.score (live : Sim k sent u v) (r : Bits) :
    Micro.score k u.drain r = Micro.score k u r := by
  cases live with
  | outer valid _ =>
    simp only [Micro.score,Node.stored,Node.drain,Node.phase,valid.drain.size,
      valid.size,valid.rank,valid.drain.rank]
  | inner valid _ =>
    simp only [Micro.score,Node.stored,Node.drain,Node.phase,valid.emit.size,valid.size]

end RCompress.Brotli.Micro
