import RCompress.Pipeline.MicroEntry

namespace RCompress.Brotli.Micro
open Wire Rolling

structure Cursor (k : Nat) where
  node : Node
  suffix : Bits
  valid : Ready k node

def Terminal : Signal → Prop
  | .move .. => False
  | _ => True

variable {k q : Nat} {u z : Node} {v : View} {bs r : Bits}
  {sent : Bytes} {f : Bytes → Option Bytes} {a b : Score} {signal : Signal}

theorem Correct.relax (hit : Correct k q sent f a signal) (decreases : Drops a b) :
    Correct k q sent f b signal := by
  cases signal with
  | bad | stop => exact hit
  | move => exact ⟨hit.1,trans hit.2 decreases⟩
  | emit => exact ⟨hit.1,trans hit.2.1 decreases,hit.2.2⟩

theorem Ready.continueTo (live : Ready k u) (go : step k q u bs = .move z r) :
    Ready k z ∧ Drops (score k z r) (score k u bs) := by
  obtain ⟨_,_,ok⟩ := live
  have valid := correct ok q bs
  rw [go] at valid
  obtain ⟨t,next,_⟩ := valid.1.known
  exact ⟨⟨_,_,next⟩,valid.2⟩

def drive (k q : Nat) (u : Node) (bs : Bits) (live : Ready k u) : Signal :=
  match hit : step k q u bs with
  | .move z r => drive k q z r (live.continueTo hit).1
  | .emit b p r => .emit b p r
  | .stop z r => .stop z r
  | .bad => .bad
termination_by score k u bs
decreasing_by exact (live.continueTo hit).2

def pull (q : Nat) (c : Cursor k) := drive k q c.node c.suffix c.valid

theorem signal_ok {sent : Bytes} {u : Node} {v : View} (s : Sim k sent u v)
    (q : Nat) (bs : Bits) (live : Ready k u) :
    Terminal (drive k q u bs live) ∧
    Correct k q sent (Future k v bs) (score k u bs) (drive k q u bs live) := by
  have ok := correct s q bs
  rw [drive];split
  next z r go =>
    rw [go] at ok
    obtain ⟨next,rel,eq⟩ := ok.1.known
    obtain ⟨endAt,done⟩ := signal_ok rel q r (live.continueTo go).1
    rw [eq]
    exact ⟨endAt,done.relax ok.2⟩
  all_goals
    rename_i hit
    rw [hit] at ok
    exact ⟨trivial,ok⟩
termination_by score k u bs
decreasing_by apply (live.continueTo (q := q) _).2;assumption

theorem pull_ok {c : Cursor k} (s : Sim k sent c.node v) (q : Nat) :
    Terminal (pull q c) ∧ Correct k q sent (Future k v c.suffix) (score k c.node c.suffix) (pull q c) :=
  signal_ok s q _ c.valid

theorem sent_out {c : Cursor k} {x : Bundle} {next : Unit → Node}
    (hit : pull q c = .emit x next r) :
    Ready k (next ()) ∧ Drops (score k (next ()) r) (score k c.node c.suffix) ∧ q ≤ x.size := by
  obtain ⟨_,_,rel⟩ := c.valid
  have ok := (pull_ok rel q).2
  rw [hit] at ok
  obtain ⟨_,next,_⟩ := ok.1.known
  exact ⟨⟨_,_,next⟩,ok.2⟩

theorem stopped {c : Cursor k} (hit : pull q c = .stop z r) : Ready k z := by
  obtain ⟨_,_,rel⟩ := c.valid
  have ok := (pull_ok rel q).2
  rw [hit] at ok
  obtain ⟨_,next,_⟩ := ok
  exact ⟨_,_,next⟩

end RCompress.Brotli.Micro
