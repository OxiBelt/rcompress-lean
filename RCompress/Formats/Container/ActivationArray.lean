import RCompress.Formats.Container.ActivationClock

namespace RCompress.Container.Activation.Clock

structure Cells where
  amount : Nat
  due : Array Nat
  todo : List Mark
  deriving Repr

namespace Cells

def get (a : Array Nat) (i : Nat) := a[i]?.getD 0

def bump (a : Array Nat) (r : Nat) := a.modify r (·+1)

/-- Charge a reached threshold immediately if it is eligible,
    otherwise increment only the array cell at its release. -/
def drain (f : Charge) (i : Nat) (b : Nat) (a : Array Nat) : List Mark → Cells
  | [] => ⟨b,a,[]⟩
  | e::xs =>
    if e.threshold ≤ f b then
      if e.release ≤ i then drain f i (b+1) a xs
      else drain f i b (bump a e.release) xs
    else ⟨b,a,e::xs⟩

def settle (f : Charge) (i : Nat) (q : Cells) := drain f i q.amount q.due q.todo

def next (i : Nat) (q : Cells) : Cells :=
  {q with amount := q.amount + get q.due (i+1)}

/-- One preallocated counter per query. The output accumulator is
    reversed once. There is no need to clear an expired counter. -/
def loop (f : Charge) : Nat → Nat → Cells → List Nat → List Nat
  | _, 0, _, rev => rev.reverse
  | i, n+1, q, rev =>
    let v := settle f i q
    loop f (i+1) n (next i v) (f v.amount::rev)

def start (b n : Nat) (xs : List Mark) : Cells := ⟨b,Array.replicate n 0,xs⟩

def prices (f : Charge) (b n : Nat) (xs : List Mark) :=
  loop f 0 n (start b n xs) []

end Cells
end RCompress.Container.Activation.Clock

namespace RCompress.Container.Activation.Clock.Cells

def total (a : Array Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total a n + get a n

variable {a : Array Nat} {i j r n : Nat}

@[simp] theorem capacity (a : Array Nat) (r : Nat) : (bump a r).size = a.size :=
  Array.size_modify

theorem get_bump (ok : j < a.size) (r : Nat) :
    get (bump a r) j = get a j + if r = j then 1 else 0 := by
  simp only [get,bump,Array.getElem?_modify,Array.getElem?_eq_getElem ok]
  split <;> simp

theorem impact (ok : n ≤ a.size) (r : Nat) :
    total (bump a r) n = total a n + if r < n then 1 else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih (by omega),get_bump ok,show total a (n+1) = total a n+get a n from rfl]
    split <;> split <;> split <;> omega

theorem zero (n i : Nat) : total (Array.replicate n 0) i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [total,ih,get,Array.getElem?_replicate]
    split <;> rfl

/-- The abstract charge at j includes exactly the deferred events
    scheduled strictly after i and through j. -/
def Represents (i amount : Nat) (a : Array Nat) (b : Charge) :=
  ∀ j, i ≤ j → j < a.size →
    amount + total a (j+1) = b j + total a (i+1)

end RCompress.Container.Activation.Clock.Cells

namespace RCompress.Container.Activation.Clock.Cells

variable {a : Array Nat} {n r i : Nat} {b : Charge}

theorem current (ok : Represents i n a b) (valid : i < a.size) : n = b i :=
  Nat.add_right_cancel (ok _ (Nat.le_refl _) valid)

theorem past (ok : Represents i n a b) (due : r ≤ i) :
    Represents i (n+1) a (add b r) := by
  intro j later room
  rw [add,ite_eq_left (Nat.le_trans due later)]
  have := ok j later room
  omega

theorem future (ok : Represents i n a b) (due : i < r) :
    Represents i n (bump a r) (add b r) := by
  intro j later room
  rw [capacity] at room
  rw [impact (show j+1 ≤ a.size from room),impact (by omega : i+1 ≤ a.size),add]
  have := ok j later room
  split <;> split <;> split <;> omega

theorem tick (ok : Represents i n a b) :
    Represents (i+1) (n+get a (i+1)) a b := by
  intro j later room
  have := ok j (by omega) room
  rw [show total a (i+1+1) = total a (i+1)+get a (i+1) from rfl]
  omega

structure Realizes (i size : Nat) (z : Cells) (q : Pending) : Prop where
  capacity : z.due.size = size
  pending : z.todo = q.todo
  paid : Represents i z.amount z.due q.paid

end RCompress.Container.Activation.Clock.Cells

namespace RCompress.Container.Activation.Clock.Cells

variable {a : Array Nat} {n r i size : Nat} {b : Charge} {z : Cells} {q : Pending}

theorem consume (f : Charge) (valid : i < size) (cap : a.size = size)
    (ok : Represents i n a b) (xs : List Mark) :
    Realizes i size (drain f i n a xs) (Clock.drain f i b xs) := by
  induction xs generalizing b a n with
  | nil => exact ⟨cap,rfl,ok⟩
  | cons e xs ih =>
    rw [drain,Clock.drain]
    have eq := current ok (by omega)
    by_cases yes : e.threshold ≤ f n
    · rw [ite_eq_left yes,ite_eq_left (show e.threshold ≤ f (b i) by rwa [← eq])]
      split
      next due => exact ih cap (past ok due)
      next later => exact ih ((capacity _ _).trans cap) (future ok (by omega))
    · rw [ite_eq_right yes,ite_eq_right (show ¬ e.threshold ≤ f (b i) by rwa [← eq])]
      exact ⟨cap,rfl,ok⟩

theorem forward (f : Charge) (valid : i < size) (rel : Realizes i size z q) :
    Realizes i size (settle f i z) (Clock.settle f i q) := by
  rw [settle,Clock.settle,rel.pending]
  exact consume f valid rel.capacity rel.paid _

theorem arrive (rel : Realizes i size z q) : Realizes (i+1) size (next i z) q :=
  ⟨rel.capacity,rel.pending,tick rel.paid⟩

theorem first (b n : Nat) (xs : List Mark) : Realizes 0 n (start b n xs) (initial b xs) := by
  refine ⟨Array.size_replicate,rfl,?_⟩
  intro j _ _
  simp [start,initial,zero]

end RCompress.Container.Activation.Clock.Cells

namespace RCompress.Container.Activation.Clock.Cells

variable {i size : Nat} {z : Cells} {q : Pending}

theorem refine_loop (f : Charge) (rel : Realizes i size z q)
    (n : Nat) (fit : i+n ≤ size) (rev : List Nat) :
    loop f i n z rev = rev.reverse ++ run f i n q := by
  induction n generalizing i z q rev with
  | zero => simp [loop,run]
  | succ n ih =>
    have ok : i < size := by omega
    have continued := forward f ok rel
    have eq := current continued.paid (by rw [continued.capacity];exact ok)
    rw [loop,run]
    rw [ih (arrive continued) (by omega),List.reverse_cons,List.append_assoc,
      List.singleton_append,eq]

theorem refine (f : Charge) (b n : Nat) (xs : List Mark) :
    prices f b n xs = run f 0 n (initial b xs) :=
  refine_loop f (first b n xs) n (by simp) []

theorem exact {f : Charge} (mono : Monotone f) (b n : Nat) {xs : List Mark}
    (ok : Ordered xs) :
    prices f b n xs = (List.range n).map (reference f b xs) := by
  rw [refine,queries mono b ok]

theorem entry {f : Charge} (mono : Monotone f) (b n : Nat) {xs : List Mark}
    (ok : Ordered xs) {j x : Nat} (hit : (prices f b n xs)[j]? = some x) :
    j < n ∧ Least (Prices f b xs j) x := by
  rw [exact mono _ _ ok,List.getElem?_map] at hit
  obtain ⟨k,atK,rfl⟩ := Option.map_eq_some_iff.mp hit
  have eq := List.getElem?_eq_some_iff.mp atK
  obtain ⟨h,rfl⟩ := eq
  rw [List.getElem_range]
  exact ⟨by simpa using h,least mono _ _ _⟩

end RCompress.Container.Activation.Clock.Cells

namespace RCompress.Container.Activation.Clock.Calendar

def schedule (k n seed : Nat) : List Mark :=
  Trials.order ((List.range k).map fun j =>
    ⟨(j*97+seed*13)%(k+8), (j*31+seed*7)%(n+3)⟩)

def blocked (xs : List Mark) (n : Nat) :=
  xs.countP (fun e => e.release ≥ n)

def uniform (k : Nat) : List Mark :=
  (List.range k).map (fun i => ⟨0,i⟩)

def samples (n : Nat) : List Nat := [1,2,31,127,16383,n+1]

end RCompress.Container.Activation.Clock.Calendar
