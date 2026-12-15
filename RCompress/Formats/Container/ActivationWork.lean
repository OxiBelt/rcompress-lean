import RCompress.Formats.Container.ActivationArray

namespace RCompress.Container.Activation.Clock.Cells

structure ChargeCount where
  probes : Nat
  deferred : Nat
  deriving Repr, BEq

namespace ChargeCount

def add (x y : ChargeCount) := ChargeCount.mk (x.probes+y.probes) (x.deferred+y.deferred)

def bill (f : Charge) (i b : Nat) : List Mark → ChargeCount
  | [] => ⟨0,0⟩
  | e::xs =>
    if e.threshold ≤ f b then
      if e.release ≤ i then add ⟨1,0⟩ (bill f i (b+1) xs)
      else add ⟨1,1⟩ (bill f i b xs)
    else ⟨1,0⟩

def all (f : Charge) : Nat → Nat → Cells → ChargeCount
  | _, 0, _ => ⟨0,0⟩
  | i, n+1, q => add (bill f i q.amount q.todo) (all f (i+1) n (next i (settle f i q)))

theorem single (f : Charge) (i b : Nat) (a : Array Nat) (xs : List Mark) :
    let saved := (drain f i b a xs).todo.length
    let charges := bill f i b xs
    charges.probes+saved = xs.length+(if saved = 0 then 0 else 1) ∧
      charges.deferred+saved ≤ xs.length := by
  dsimp only
  induction xs generalizing b a with
  | nil => simp [bill,drain]
  | cons e xs ih =>
    rw [drain,bill,List.length_cons]
    split
    next =>
      split
      next =>
        have := ih (b+1) a
        simp only [add];omega
      next =>
        have := ih b (bump a e.release)
        simp only [add];omega
    next => simp;omega

theorem empty (f : Charge) (i n b : Nat) (a : Array Nat) :
    all f i n ⟨b,a,[]⟩ = ⟨0,0⟩ := by
  induction n generalizing b i with
  | zero => rfl
  | succ n ih =>
    simp only [all,bill,settle,next,drain,ih]
    rfl

end ChargeCount
end RCompress.Container.Activation.Clock.Cells

namespace RCompress.Container.Activation.Clock.Cells.ChargeCount

theorem traffic (f : Charge) (i n : Nat) (q : Cells) :
    let total := all f i n q
    total.probes ≤ q.todo.length+n-1 ∧ total.deferred ≤ q.todo.length := by
  induction n generalizing i q with
  | zero => simp [all]
  | succ n ih =>
    dsimp only
    have one := single f i q.amount q.due q.todo
    have rest := ih (i+1) (next i (settle f i q))
    dsimp only [settle,next] at one rest
    rw [all]
    simp only [add,settle,next]
    by_cases none : (drain f i q.amount q.due q.todo).todo.length = 0
    · rw [ite_eq_left none] at one
      have nil := List.eq_nil_of_length_eq_zero none
      rw [nil,empty]
      dsimp only
      omega
    · rw [ite_eq_right none] at one
      omega

theorem horizon (f : Charge) (b n : Nat) (xs : List Mark) :
    let total := all f 0 n (start b n xs)
    total.probes ≤ xs.length+n-1 ∧ total.deferred ≤ xs.length :=
  traffic f _ _ _

end RCompress.Container.Activation.Clock.Cells.ChargeCount

namespace RCompress.Container.Activation.Clock.Cells.ChargeCount

def worst (f : Charge) (k : Nat) :=
  List.replicate k (Mark.mk 0 0) ++ [⟨f k+1,0⟩]

theorem legal (f : Charge) (k : Nat) : Ordered (worst f k) := by
  rw [Ordered,worst,List.pairwise_append]
  exact ⟨by simp,by simp,fun a h b _ => by rw [List.eq_of_mem_replicate h];exact Nat.zero_le _⟩

theorem zero_due (n i : Nat) : get (Array.replicate n 0) i = 0 := by
  rw [get,Array.getElem?_replicate];split <;> rfl

theorem hold (f : Charge) (i n k size : Nat) :
    all f i n ⟨k,Array.replicate size 0,[⟨f k+1,0⟩]⟩ = ⟨n,0⟩ := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [all,bill,settle,next,drain,show ¬ f k+1 ≤ f k by omega,zero_due,ih,add,Nat.add_comm]

theorem saturated (f : Charge) (b k : Nat) (a : Array Nat) (rows : List Mark) :
    drain f 0 b a (List.replicate k (Mark.mk 0 0) ++ rows) = drain f 0 (b+k) a rows ∧
    (bill f 0 b (List.replicate k (Mark.mk 0 0) ++ rows)).probes =
      k + (bill f 0 (b+k) rows).probes := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    have ⟨d,c⟩ := ih (b+1)
    rw [List.replicate_succ,List.cons_append,drain,bill]
    simp only [Nat.zero_le,↓reduceIte,add,d,c,show b+1+k = b+(k+1) by omega]
    exact ⟨trivial,by omega⟩

theorem tight (f : Charge) (k n : Nat) :
    let xs := worst f k
    xs.length = k+1 ∧
      (all f 0 (n+1) (start 0 (n+1) xs)).probes = k+1+n := by
  dsimp only [worst]
  obtain ⟨d,c⟩ := saturated f 0 k (Array.replicate (n+1) 0) [⟨f k+1,0⟩]
  simp only [Nat.zero_add] at d c
  refine ⟨by simp,?_⟩
  rw [all]
  simp only [start,add,settle,next,d,c]
  simp [bill,drain,show ¬ f k+1 ≤ f k by omega,zero_due,hold]

theorem deferredMax (f : Charge) (k n : Nat) :
    let xs := List.replicate k (Mark.mk 0 1)
    (all f 0 (n+2) (start 0 (n+2) xs)).deferred = k := by
  let xs := List.replicate k (Mark.mk 0 1)
  have cap := (horizon f 0 (n+2) xs).2
  have len : xs.length = k := List.length_replicate ..
  rw [len] at cap
  have first : (bill f 0 0 xs).deferred = k := by
    clear cap len
    unfold xs
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,bill,add,ih,Nat.add_comm]
  dsimp only
  apply Nat.le_antisymm cap
  rw [all]
  change k ≤ (bill f 0 0 xs).deferred+_
  rw [first];omega

end RCompress.Container.Activation.Clock.Cells.ChargeCount

namespace RCompress.Container.Activation.Clock.Meter

def repeated (xs : List Mark) (n : Nat) :=
  ((List.range n).map fun i => probes frame 0 (eligible i xs)).sum

def paths (k n : Nat) : List (String × List Mark) :=
  [("tests",Cells.ChargeCount.worst frame k),
   ("writes",List.replicate (k+1) ⟨0,1⟩),
   ("vary",Calendar.schedule (k+1) n 3),
   ("never",List.replicate (k+1) ⟨100,0⟩)]

end RCompress.Container.Activation.Clock.Meter
