import RCompress.Formats.Zstd.Joint.ContextLimits

namespace RCompress.Zstd.Joined.Stored.Compact.Context.Sweep

def Ordered (xs : List Peak) := xs.Pairwise fun u v => u.pos ≤ v.pos

def raise (p : Int) : Option Int → Option Int
  | none => some p
  | some m => some (max p m)

def accepts (credit : Int) (l : Peak) : Option Int → Bool
  | none => true
  | some m => decide (l.value+m ≤ credit)

def Holds (credit : Int) (m : Option Int) (ls ps : List Peak) :=
  ∀ l ∈ ls, accepts credit l m ∧ ∀ p ∈ ps, Compatible credit l p

variable {credit : Int} {m : Option Int} {l p : Peak} {ls ps : List Peak}

theorem raised (credit : Int) (l : Peak) (p : Int) (m : Option Int) :
    accepts credit l (raise p m) ↔ accepts credit l m ∧ l.value+p ≤ credit := by
  cases m <;> simp only [accepts,raise,decide_eq_true_eq,true_and]
  omega

theorem consume (before : ∀ u ∈ ls, p.pos < u.pos) :
    Holds credit m ls (p::ps) ↔ Holds credit (raise p.value m) ls ps := by
  constructor
  · intro ok u hit
    obtain ⟨passed,all⟩ := ok u hit
    exact ⟨(raised ..).mpr ⟨passed,all _ List.mem_cons_self (before _ hit)⟩,
      fun q mem => all _ (List.mem_cons_of_mem _ mem)⟩
  · intro ok u hit
    obtain ⟨passed,all⟩ := ok u hit
    have cost := (raised ..).mp passed
    rw [List.forall_mem_cons]
    exact ⟨cost.1,fun _ => cost.2,all⟩

theorem next (later : ∀ q ∈ ps, l.pos ≤ q.pos) :
    Holds credit m (l::ls) ps ↔ accepts credit l m ∧ Holds credit m ls ps := by
  unfold Holds
  rw [List.forall_mem_cons]
  have skip : ∀ q ∈ ps, Compatible credit l q :=
    fun q hit lt => (Nat.not_lt_of_ge (later _ hit) lt).elim
  rw [and_iff_left skip]

def charge (r : Bool × Nat) := (r.1,r.2+1)

/-- Consume one run or discharge one limit on every nonfinal step. -/
def go (credit : Int) : Nat → Option Int → List Peak → List Peak → Bool × Nat
  | 0,_,left,_ => (left.isEmpty,0)
  | _+1,_,[],_ => (true,0)
  | fuel+1,seen,l::ls,[] =>
    if accepts credit l seen then charge (go credit fuel seen ls []) else (false,1)
  | fuel+1,seen,l::ls,p::ps =>
    if p.pos < l.pos then
      charge (go credit fuel (raise p.value seen) (l::ls) ps)
    else if accepts credit l seen then
      charge (go credit fuel seen ls (p::ps))
    else (false,1)

theorem cost (credit : Int) (fuel : Nat) (m : Option Int) (ls ps : List Peak) :
    (go credit fuel m ls ps).2 ≤ fuel := by
  induction fuel generalizing m ls ps with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases ls with
    | nil => exact Nat.zero_le _
    | cons l ls =>
      cases ps <;> rw [go] <;> repeat' split
      all_goals first | exact Nat.succ_le_succ (Nat.zero_le _) | exact Nat.succ_le_succ (ih ..)

theorem correct {fuel : Nat} (space : ls.length + ps.length ≤ fuel)
    (one : Ordered ls) (two : Ordered ps) :
    (go credit fuel m ls ps).1 ↔ Holds credit m ls ps := by
  induction fuel generalizing m ls ps with
  | zero =>
    have empty : ls = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ls;simp [go,Holds]
  | succ fuel ih =>
    cases ls with
    | nil => simp [go,Holds]
    | cons l ls =>
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp one
      cases ps with
      | nil =>
        rw [go,next (by simp)]
        split
        next yes =>
          rw [and_iff_right yes]
          exact ih (by simpa using space) rest two
        next no => simp [no]
      | cons p ps =>
        obtain ⟨low,tail⟩ := List.pairwise_cons.mp two
        simp only [List.length_cons] at space
        rw [go]
        split
        next smaller =>
          rw [consume (by
            rw [List.forall_mem_cons]
            exact ⟨smaller,fun x h => Nat.lt_of_lt_of_le smaller (first x h)⟩)]
          exact ih (by rw [List.length_cons];omega) one tail
        next larger =>
          have le := Nat.le_of_not_gt larger
          rw [next (by
            rw [List.forall_mem_cons]
            exact ⟨le,fun x h => Nat.le_trans le (low x h)⟩)]
          split
          next yes =>
            rw [and_iff_right yes]
            exact ih (by rw [List.length_cons];omega) rest two
          next no => simp [no]

def run (credit : Int) (ls ps : List Peak) := go credit (ls.length+ps.length) none ls ps

theorem exact (a : Ordered ls) (b : Ordered ps) :
    (run credit ls ps).1 ↔ Safe credit ls ps := by
  rw [run,correct (Nat.le_refl _) a b]
  simp only [Holds,accepts,true_and,Safe]

end RCompress.Zstd.Joined.Stored.Compact.Context.Sweep
