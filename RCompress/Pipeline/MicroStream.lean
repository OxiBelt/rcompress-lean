import RCompress.Pipeline.MicroPacket

namespace RCompress.Brotli.Micro
open Wire Rolling

def initial (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat) : Cursor k :=
  ⟨.outer (.start ctx src ext),[],⟨[],.outer (.start ctx src ext),.outer .start (Nat.zero_le _)⟩⟩

def Cursor.eof {k : Nat} (c : Cursor k) :=
  match c.node with
  | .outer (.done ..) => decide (Resume.EndFill c.suffix)
  | _ => false

def finalize {k : Nat} (d : Option (Sink k)) : Option Bytes := do
  let z ← d
  if z.current.eof then some (z.output.toList++z.current.node.out.toList) else none

def post {k : Nat} (c : Cursor k) (xs : Bytes) : Cursor k :=
  {c with suffix := c.suffix++unpack xs}

def receive {k : Nat} (q : Nat) (d : Option (Sink k)) (xs : Bytes) : Option (Sink k) := do
  let prior ← d
  collect q (post prior.current xs) prior.output

def run (ctx : ContextTables) (src : Sources) (ext : Bool) (k q : Nat) (parts : List Bytes) :=
  finalize (parts.foldl (receive q) (some ⟨#[],initial ctx src ext k⟩))

variable {k q : Nat} {f : Bytes → Option Bytes} {d : Option (Sink k)}
  {sent : Bytes} {c : Cursor k}

theorem begins (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat) :
    Idle k [] (Resume.decode ctx src ext k) (initial ctx src ext k) := by
  refine ⟨.outer (.start ctx src ext),.outer .start (Nat.zero_le _),rfl,?_⟩
  have yes := Resume.pump_settled k (.start ctx src ext) []
  rw [Resume.pump_none (by rfl : Resume.read (.start ctx src ext) [] = none)] at yes
  exact yes

theorem Idle.finish (ok : Idle k sent f c) :
    (if c.eof then some (sent++c.node.out.toList) else none) = f [] := by
  obtain ⟨v,sim,eq,quiet⟩ := ok
  rw [eq,Future,unpack_nil,List.append_nil]
  obtain ⟨u,bs,live⟩ := c
  dsimp only at *
  cases sim with
  | inner valid cap => exact Eq.symm quiet
  | @outer u s rel cap =>
    have same : Resume.pump k s bs = ⟨s,bs⟩ := Resume.Settled.id quiet
    rw [result,same]
    cases rel with
    | done ok =>
      simp only [Cursor.eof,Node.out,Node.stored,State.stored,Resume.Cursor.finish,ok.1.2,
        decide_eq_true_eq]
    | _ => rfl

theorem Valid.finish (ok : Valid k d f) : finalize d = f [] := by
  cases d with
  | none => exact (ok []).symm
  | some a => exact Idle.finish ok

theorem extend (pos : 0 < q) (xs : Bytes) (ok : Valid k d f) :
    Valid k (receive q d xs) (fun input => f (xs++input)) := by
  cases d with
  | none => exact fun _ => ok _
  | some d =>
    obtain ⟨v,rel,eq,_⟩ := ok
    apply correctPacket pos (post d.current xs)
    refine ⟨v,rel,?_⟩
    funext input
    rw [eq,Future,post,Future,unpack_append,List.append_assoc]

theorem simulation (pos : 0 < q) (parts : List Bytes) (ok : Valid k d f) :
    finalize (parts.foldl (receive q) d) = f parts.flatten := by
  induction parts generalizing d f with
  | nil => exact ok.finish
  | cons x xs ih => exact ih (extend pos x ok)

theorem exact (ctx : ContextTables) (src : Sources) (ext : Bool)
    (k : Nat) (pos : 0 < q) (parts : List Bytes) :
    run ctx src ext k q parts = Brotli.decode ctx src ext k parts.flatten :=
  (simulation (d := some ⟨#[],initial ctx src ext k⟩) (f := Resume.decode ctx src ext k)
    pos parts (begins ..)).trans (Resume.decode_eq ..)

end RCompress.Brotli.Micro
