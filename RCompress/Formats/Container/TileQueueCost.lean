import RCompress.Formats.Container.TileLinear

namespace RCompress.Container.Tiles.Blocks.Restart.Fifo.Side
open Search

/-- Number of entries moved by the reversal inside make. -/
def moved : List Ticket → List Ticket → Nat
  | [],r => r.length
  | _::_,_ => 0

theorem potential (h r : List Ticket) :
    moved h r + (make h r).rev.length = r.length := by
  cases h <;> simp [moved,make]

def expiration (d i : Nat) (q : Side) :=
  match q.head with
  | [] => 0
  | t::ts => if live d i t then 0 else moved ts q.rev

def work (d i : Nat) (kind : Bool) (new : Ticket) (q : Side) :=
  let kept := q.trim d i
  q.expiration d i + if new.marked = kind then moved kept.head (new::kept.rev) else 0

theorem after_trim (d i : Nat) (q : Side) :
    q.expiration d i + (q.trim d i).rev.length = q.rev.length := by
  cases eq : q.head with
  | nil => simp [expiration,trim,eq]
  | cons t ts =>
    cases hit : live d i t <;> simp [expiration,trim,eq,hit,potential]

theorem after_add (d i : Nat) (kind : Bool) (new : Ticket) (q : Side) :
    work d i kind new q + (update d i kind new q).rev.length =
      q.rev.length + if new.marked = kind then 1 else 0 := by
  simp only [work,update]
  split
  · rw [insert,Nat.add_assoc,potential,List.length_cons,← Nat.add_assoc,after_trim]
  · simp [after_trim]

end RCompress.Container.Tiles.Blocks.Restart.Fifo.Side

namespace RCompress.Container.Tiles.Blocks.Restart.Fifo
open Search

def delayed (q : State) := q.low.rev.length + q.high.rev.length

def movement (c d : Nat) (q : State) (x : Word) :=
  let new := openRun c d q.size x q.best
  q.low.work d q.size false new + q.high.work d q.size true new

theorem balance (c d : Nat) (q : State) (x : Word) :
    movement c d q x + delayed (step c d q x) = delayed q+1 := by
  let t := openRun c d q.size x q.best
  have a := q.low.after_add d q.size false t
  have b := q.high.after_add d q.size true t
  dsimp only [delayed,step,movement]
  cases h : t.marked <;> rw [h] at a b <;> dsimp only [t] at a b <;>
    simp only [↓reduceIte,Bool.false_eq_true,Bool.true_eq_false] at a b <;> omega

end RCompress.Container.Tiles.Blocks.Restart.Fifo

namespace RCompress.Container.Tiles.Blocks.Restart.Fifo

def moves (c d : Nat) (q : State) : List Word → Nat
  | [] => 0
  | x::xs => movement c d q x + moves c d (step c d q x) xs

def probes (q r : State) :=
  (!q.low.head.isEmpty).toNat + (!q.high.head.isEmpty).toNat +
  (!r.low.head.isEmpty && !r.high.head.isEmpty).toNat

def tests (c d : Nat) (q : State) : List Word → Nat
  | [] => 0
  | x::xs =>
    let r := step c d q x
    probes q r + tests c d r xs

theorem potential (c d : Nat) (q : State) (xs : List Word) :
    moves c d q xs + delayed (xs.foldl (step c d) q) = delayed q + xs.length := by
  induction xs generalizing q with
  | nil => simp [moves]
  | cons x xs ih =>
    rw [moves,List.foldl_cons,Nat.add_assoc,ih,← Nat.add_assoc,balance,List.length_cons]
    omega

theorem comparisons (c d : Nat) (q : State) (xs : List Word) :
    tests c d q xs ≤ 3*xs.length := by
  induction xs generalizing q with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have limit (a b : State) : probes a b ≤ 3 := by
      unfold probes
      have h (t : Bool) : t.toNat ≤ 1 := by cases t <;> decide
      exact Nat.add_le_add (Nat.add_le_add (h _) (h _)) (h _)
    have left := limit q (step c d q x)
    have rest := ih (step c d q x)
    simp only [tests,List.length_cons]
    omega

theorem linear (c d : Nat) (xs : List Word) :
    moves c d start xs ≤ xs.length ∧ tests c d start xs ≤ 3*xs.length := by
  have h := potential c d start xs
  rw [show delayed start = 0 from rfl] at h
  exact ⟨by omega,comparisons ..⟩

end RCompress.Container.Tiles.Blocks.Restart.Fifo

namespace RCompress.Container.Tiles.Blocks.Restart.Fifo
open Search

/-- Read descending cut points by advancing only through the remaining reversed input. -/
def extract (back : List Word) (n : Nat) (out : Plan) : List Nat → Plan
  | [] => out
  | i::is =>
    let (rest,more) := back.splitAt (n-i)
    extract more (min i n) (rest.reverse::out) is

theorem correct (xs : List Word) (out : Plan) (cuts : List Nat) :
    extract xs.reverse xs.length out cuts = reconstruct xs cuts ++ out := by
  induction cuts generalizing xs out with
  | nil => rfl
  | cons i is ih =>
    rw [extract,List.splitAt_eq]
    dsimp only
    rw [← List.reverse_drop,← List.reverse_take,List.reverse_reverse,
      ← List.length_take,ih,reconstruct,List.append_assoc,List.singleton_append]

def visits (n : Nat) : List Nat → Nat
  | [] => 0
  | i::is => n-i + visits (min i n) is

theorem visit_bound (n : Nat) (cuts : List Nat) : visits n cuts ≤ n := by
  induction cuts generalizing n with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    rw [visits]
    have := ih (min i n)
    omega

theorem count (xs : List Word) (is : List Nat) : (reconstruct xs is).length = is.length := by
  induction is generalizing xs with
  | nil => rfl
  | cons i is ih => simp [reconstruct,ih]

theorem nonempty {d : Nat} {rs : Plan} (ok : Slices d rs) :
    rs.length ≤ rs.flatten.length := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons g rs ih =>
    obtain ⟨⟨pos,_⟩,valid⟩ := List.forall_mem_cons.mp ok
    rw [List.flatten_cons,List.length_append,List.length_cons]
    have := ih valid
    omega

def recover (c d : Nat) (xs : List Word) :=
  extract xs.reverse xs.length [] (run c d xs).best.starts

theorem result (c d : Nat) (xs : List Word) : recover c d xs = plan c d xs := by
  rw [recover,correct,List.append_nil,plan]

theorem restore_cost {c d : Nat} (ok : 4 ≤ c) (depth : 0 < d) {xs : List Word}
    (live : ∀ x ∈ xs, 0 < span x) :
    let path := (run c d xs).best.starts
    path.length ≤ xs.length ∧ visits xs.length path ≤ xs.length := by
  have sol := best ok depth live
  have size := nonempty sol.valid
  rw [count,sol.source] at size
  exact ⟨size,visit_bound ..⟩

end RCompress.Container.Tiles.Blocks.Restart.Fifo
