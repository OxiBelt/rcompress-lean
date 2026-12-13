import RCompress.Formats.Zstd.Huffman.LaneTicket

namespace RCompress.Zstd.Huffman.Forward
open Wire Literals

structure Cursor where
  src : Bytes
  dst : Descending

def load (xs : Bytes) (phase : Nat) : Cursor := ⟨xs,Descending.start phase⟩

def stepLane (f : Descending → UInt8 → Descending) (p : Cursor) : Cursor :=
  match p.src with
  | [] => p
  | x::xs => ⟨xs,f p.dst x⟩

structure Lanes where
  a : Cursor
  b : Cursor
  c : Cursor
  d : Cursor

def tick (f : Descending → UInt8 → Descending) (c : Lanes) :=
  Lanes.mk (stepLane f c.a) (stepLane f c.b) (stepLane f c.c) (stepLane f c.d)

def issue (f : Descending → UInt8 → Descending) : Nat → Lanes → Lanes
  | 0,p => p
  | n+1,p => issue f n (tick f p)

def drainLane (f : Descending → UInt8 → Descending) (p : Cursor) : Cursor :=
  ⟨[],p.src.foldl f p.dst⟩

theorem drain_eq (f : Descending → UInt8 → Descending) (p : Cursor) :
    drainLane f (stepLane f p) = drainLane f p ∧
    (stepLane f p).src.length = p.src.length-1 := by
  rcases p with ⟨_|⟨x,xs⟩,d⟩ <;> exact ⟨rfl,rfl⟩

def finish (f : Descending → UInt8 → Descending) (p : Lanes) :=
  Lanes.mk (drainLane f p.a) (drainLane f p.b) (drainLane f p.c) (drainLane f p.d)

def bound (p : Lanes) (n : Nat) :=
  p.a.src.length ≤ n ∧ p.b.src.length ≤ n ∧ p.c.src.length ≤ n ∧ p.d.src.length ≤ n

theorem lockstep (f : Descending → UInt8 → Descending) {p : Lanes} {n : Nat}
    (ok : bound p n) : issue f n p = finish f p := by
  induction n generalizing p with
  | zero =>
    obtain ⟨a,b,c,d⟩ := ok
    have nil {ys : Bytes} (h : ys.length ≤ 0) : ys = [] := List.length_eq_zero_iff.mp (by omega)
    rcases p with ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩
    dsimp only at a b c d
    simp only [issue,finish,drainLane,nil a,nil b,nil c,nil d,List.foldl_nil]
  | succ n ih =>
    have next : bound (tick f p) n := by
      simp only [bound,tick,(drain_eq f _).2]
      unfold bound at ok;omega
    rw [issue,ih next]
    simp only [finish,tick,(drain_eq f _).1]

def seed (xs : Bytes) (a b c d : Nat) :=
  Lanes.mk (load (lane xs 0) a) (load (lane xs 1) b) (load (lane xs 2) c) (load (fourth xs) d)

theorem fits (xs : Bytes) (a b c d : Nat) : bound (seed xs a b c d) (chunk xs.length) := by
  simp only [bound,seed,load,lane,fourth,List.length_take,List.length_drop,chunk]
  omega

def parallel (tab : Array Reservoir) (xs : Bytes) (a b c d : Nat) :=
  let out := issue (push tab) (chunk xs.length) (seed xs a b c d)
  joinFour out.a.dst.output out.b.dst.output out.c.dst.output out.d.dst.output

theorem equivalent (tab : Array Reservoir) (xs : Bytes) (a b c d : Nat) :
    parallel tab xs a b c d = (Ticket.four a b c d).write tab xs := by
  rw [parallel,lockstep _ (fits xs a b c d)]
  rfl

def remaining (p : Lanes) :=
  p.a.src.length + p.b.src.length + p.c.src.length + p.d.src.length

def rounds (f : Descending → UInt8 → Descending) : Nat → Lanes → List Nat
  | 0,_ => []
  | n+1,p => (remaining p - remaining (tick f p)) :: rounds f n (tick f p)

def Feasible (n : Nat) (loads : List Nat) := loads.sum = n ∧ ∀ w ∈ loads, w ≤ 4

theorem counted (f : Descending → UInt8 → Descending) (n : Nat) (p : Lanes) :
    (rounds f n p).length = n ∧
    (rounds f n p).sum + remaining (issue f n p) = remaining p ∧
    ∀ w ∈ rounds f n p, w ≤ 4 := by
  induction n generalizing p with
  | zero => simp [rounds,issue]
  | succ n ih =>
    have step : remaining (tick f p) ≤ remaining p ∧ remaining p ≤ remaining (tick f p)+4 := by
      simp only [remaining,tick,(drain_eq f _).2];omega
    obtain ⟨len,sz,cap⟩ := ih (tick f p)
    rw [rounds,List.length_cons,len,issue,List.sum_cons,List.forall_mem_cons]
    exact ⟨rfl,by omega,by omega,cap⟩

theorem minimum (xs : Bytes) (a b c d : Nat) (tab : Array Reservoir) :
    let trace := rounds (push tab) (chunk xs.length) (seed xs a b c d)
    Feasible xs.length trace ∧ trace.length = chunk xs.length ∧
      ∀ rival, Feasible xs.length rival → trace.length ≤ rival.length := by
  have all := congrArg List.length (join xs)
  simp only [List.length_append] at all
  have req : remaining (seed xs a b c d) = xs.length := all
  obtain ⟨len,sz,cap⟩ := counted (push tab) (chunk xs.length) (seed xs a b c d)
  rw [req,lockstep _ (fits ..),show remaining (finish (push tab) (seed xs a b c d)) = 0 from rfl,
    Nat.add_zero] at sz
  refine ⟨⟨sz,cap⟩,len,?_⟩
  intro rival ok
  have max (ys : List Nat) (limit : ∀ w ∈ ys, w ≤ 4) : ys.sum ≤ ys.length*4 := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      obtain ⟨first,tail⟩ := List.forall_mem_cons.mp limit
      rw [List.sum_cons,List.length_cons];specialize ih tail;omega
  have := max rival ok.2
  rw [ok.1] at this
  rw [len,chunk];omega

end RCompress.Zstd.Huffman.Forward
