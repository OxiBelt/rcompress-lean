import RCompress.Algorithms.Longer

namespace RCompress.LZ.Graph
open HashIndex

/-- Descending source positions make a window miss terminal. -/
def early (g : Graph) (i : Nat) (w : Token) : Nat → List Nat → Token
  | 0, _ | _, [] => w
  | k+1, j::js =>
    if cap g.limits g.input i ≤ w.size ∨ g.limits.window < i-j then w
    else early g i (g.update i j w) k js

theorem expired (g : Graph) (i : Nat) (w : Token) (depth : Nat) (js : List Nat)
    (out : ∀ j ∈ js, g.limits.window < i-j) : g.run i w depth js = w := by
  induction depth generalizing js with
  | zero => rfl
  | succ n ih =>
    cases js with
    | nil => rfl
    | cons j js =>
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp out
      have miss : g.improve i j w = w := by simp [improve_eq,bestOf,test,Nat.not_le_of_gt first]
      rw [run,miss,ih js rest,ite_self]

theorem early_eq (g : Graph) (i : Nat) (w : Token) (depth : Nat) (js : List Nat)
    (desc : js.Pairwise (· > ·)) : g.early i w depth js = g.run i w depth js := by
  induction depth generalizing js w with
  | zero => rfl
  | succ k ih =>
    cases js with
    | nil => rfl
    | cons j js =>
      obtain ⟨order,tail⟩ := List.pairwise_cons.mp desc
      by_cases stop : g.limits.window < i-j
      · have old : ∀ x ∈ j::js, g.limits.window < i-x := by
          intro x mem
          rcases List.mem_cons.mp mem with rfl | later
          · exact stop
          · have := order x later;omega
        rw [expired g i w _ _ old,early,ite_eq_left (.inr stop)]
      · simp only [early,run,stop,or_false,update_eq,ih _ _ tail]

def longestAt (g : Graph) (i : Nat) := g.early i (g.seed i) g.depth (row g.index i)

variable {g : Graph} {i depth slots : Nat} {a : Buffer} {p : Limits}

def Ordered (g : Graph) := ∀ i, (row g.index i).Pairwise (· > ·)

theorem order (p : Limits) (a : Buffer) (slots depth : Nat) :
    (indexed p a slots depth).Ordered := row_order slots a

theorem longestAt_eq (sorted : g.Ordered) (i : Nat) : g.longestAt i = g.pick i :=
  early_eq _ _ _ _ _ (sorted i)

theorem longestAt_valid (sorted : g.Ordered) (inside : i < g.input.size) :
    g.Allowed i (g.longestAt i) := by rw [longestAt_eq sorted];exact pick_ok inside

theorem longestAt_exact {t : Token} (sorted : g.Ordered) (allowed : g.Allowed i t) :
    t.size ≤ (g.longestAt i).size := by rw [longestAt_eq sorted];exact pick_longest allowed

theorem longestAt_full {t : Token} (legal : Edge p a i t)
    (length : 3 ≤ p.minLength) (budget : p.window ≤ depth) (slots : Nat) :
    t.size ≤ ((indexed p a slots depth).longestAt i).size :=
  longestAt_exact (order p a slots depth) ((full_iff length budget).mpr legal)

structure Strategy (g : Graph) where
  next : Nat → Token
  valid : ∀ i < g.input.size, g.Allowed i (next i)

def greedy (g : Graph) (sorted : g.Ordered) : Strategy g :=
  ⟨g.longestAt,fun _ => longestAt_valid sorted⟩

/-- Every proposal makes positive progress. Accumulating in reverse
    avoids recursion on the call stack for literal-heavy inputs. -/
def walk (strategy : Strategy g) (i : Nat) (acc : List Token) :=
  if _inRange : i < g.input.size then
    let t := strategy.next i
    walk strategy (i+t.size) (t::acc)
  else acc.reverse
termination_by g.input.size-i
decreasing_by
  have := (strategy.valid i _inRange).1.move
  omega

theorem walk_route (strategy : Strategy g) (i : Nat) (acc : List Token) :
    ∃ ts, g.Route i ts ∧ walk strategy i acc = acc.reverse ++ ts := by
  rw [walk]
  split
  next live =>
    have h := strategy.valid i live
    obtain ⟨ts,valid,eq⟩ :=
      walk_route strategy (i+(strategy.next i).size) (strategy.next i::acc)
    exact ⟨_::ts,⟨h,valid⟩,by rw [eq];simp⟩
  next endPos => exact ⟨[],Nat.le_of_not_gt endPos,(List.append_nil _).symm⟩
termination_by g.input.size-i
decreasing_by
  have := (strategy.valid i (by assumption)).1.move
  omega

def parse (strategy : Strategy g) (i : Nat) := walk strategy i []

theorem parse_ok (strategy : Strategy g) (i : Nat) : g.Route i (parse strategy i) := by
  obtain ⟨ts,h,eq⟩ := walk_route strategy i []
  rw [parse,eq]
  exact h

def encode (p : Limits) (slots depth : Nat) (h xs : Bytes) :=
  let a := (h ++ xs).toArray
  parse (greedy (indexed p a slots depth) (order p a slots depth)) h.length

theorem encode_spec (p : Limits) (slots depth : Nat) (h xs : Bytes) :
    Expands p h (encode p slots depth h xs) xs :=
  (parse_initial p h xs _).mp
    (legal_route (parse_ok (greedy _ (order p (h ++ xs).toArray slots depth)) _))

end RCompress.LZ.Graph
