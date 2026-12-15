import RCompress.Formats.Container.PlacedFrame

namespace RCompress.Container.Activation.Clock

/-- A threshold is relevant to precisely the queries at or
    after its release. Threshold order need not be release order. -/
structure Mark where
  threshold : Nat
  release : Nat
  deriving Repr, BEq, DecidableEq

def Ordered (xs : List Mark) :=
  xs.Pairwise (fun a b => a.threshold ≤ b.threshold)

def eligible (i : Nat) (xs : List Mark) :=
  xs.filterMap fun a => if a.release ≤ i then some a.threshold else none

def Prices (f : Charge) (b : Nat) (xs : List Mark) (i : Nat) (x : Nat) :=
  quote f b (eligible i xs) x

def reference (f : Charge) (b : Nat) (xs : List Mark) (i : Nat) :=
  solve f b (eligible i xs)

structure Pending where
  paid : Nat → Nat
  todo : List Mark

def initial (b : Nat) (xs : List Mark) : Pending := ⟨fun _ => b,xs⟩

def answer (f : Charge) (q : Pending) (i : Nat) :=
  sweep f (q.paid i) (eligible i q.todo)

end RCompress.Container.Activation.Clock

namespace RCompress.Container.Activation.Clock

/-- Include a forced increment in every query to which it applies. -/
def add (b : Nat → Nat) (r i : Nat) := b i + if r ≤ i then 1 else 0

def drain (f : Charge) (i : Nat) (b : Nat → Nat) : List Mark → Pending
  | [] => ⟨b,[]⟩
  | a::xs => if a.threshold ≤ f (b i) then drain f i (add b a.release) xs else ⟨b,a::xs⟩

def settle (f : Charge) (i : Nat) (q : Pending) := drain f i q.paid q.todo

def run (f : Charge) : Nat → Nat → Pending → List Nat
  | _, 0, _ => []
  | i, n+1, q =>
    let v := settle f i q
    f (v.paid i) :: run f (i+1) n v

end RCompress.Container.Activation.Clock

namespace RCompress.Container.Activation.Clock

variable {f b : Charge} {i j : Nat} {a : Mark}

theorem mono_add (ok : Monotone b) (r : Nat) : Monotone (add b r) := by
  intro x y le
  have := ok le
  unfold add
  split <;> split <;> omega

theorem eligible_cons (i : Nat) (a : Mark) (xs : List Mark) :
    eligible i (a::xs) = if a.release ≤ i then a.threshold::eligible i xs else eligible i xs := by
  by_cases h : a.release ≤ i <;> simp [eligible,h]

theorem force (mono : Monotone f) (ok : Monotone b) (seen : a.threshold ≤ f (b i))
    (later : i ≤ j) (xs : List Mark) :
    answer f ⟨add b a.release,xs⟩ j = answer f ⟨b,a::xs⟩ j := by
  simp only [answer,eligible_cons,add]
  by_cases active : a.release ≤ j
  · have now := Nat.le_trans seen (mono (ok later))
    rw [ite_eq_left active,ite_eq_left active,sweep,ite_eq_left now]
  · simp [active]

theorem preserve (mono : Monotone f) (ok : Monotone b) (i : Nat) (xs : List Mark) :
    Monotone (drain f i b xs).paid ∧
      ∀ j, i ≤ j → answer f (drain f i b xs) j = answer f ⟨b,xs⟩ j := by
  induction xs generalizing b with
  | nil => exact ⟨ok,fun _ _ => rfl⟩
  | cons a xs ih =>
    rw [drain]
    split
    next hit =>
      obtain ⟨new,eq⟩ := ih (mono_add ok a.release)
      exact ⟨new,fun j ge => (eq j ge).trans (force mono ok hit ge xs)⟩
    next => exact ⟨ok,fun _ _ => rfl⟩

end RCompress.Container.Activation.Clock

namespace RCompress.Container.Activation.Clock

variable {f b : Charge} {xs : List Mark}

theorem keys {k i : Nat} (h : k ∈ eligible i xs) : ∃ a ∈ xs, a.threshold = k := by
  obtain ⟨a,mem,yes⟩ := List.mem_filterMap.mp h
  split at yes
  · exact ⟨_,mem,Option.some.inj yes⟩
  · contradiction

theorem sorted (ok : Ordered xs) (i : Nat) : (eligible i xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ok
    rw [eligible_cons]
    split
    · apply List.pairwise_cons.mpr
      refine ⟨?_,ih tail⟩
      intro k mem
      obtain ⟨t,h,rfl⟩ := keys mem
      exact head _ h
    · exact ih tail

theorem stop (f : Charge) (i : Nat) (b : Nat → Nat) (ok : Ordered xs) :
    Ordered (drain f i b xs).todo ∧ answer f (drain f i b xs) i = f ((drain f i b xs).paid i) := by
  induction xs generalizing b with
  | nil => exact ⟨.nil,rfl⟩
  | cons a xs ih =>
    rw [drain]
    split
    · exact ih _ (List.pairwise_cons.mp ok).2
    next no =>
      refine ⟨ok,?_⟩
      change sweep f (b i) (eligible i (a::xs)) = _
      cases h : eligible i (a::xs) with
      | nil => rfl
      | cons t ts =>
        obtain ⟨v,mem,rfl⟩ := keys (show t ∈ eligible i (a::xs) by simp [h])
        have ge : a.threshold ≤ v.threshold := (List.mem_cons.mp mem).elim
          (fun eq => by rw [eq];exact Nat.le_refl _) ((List.pairwise_cons.mp ok).1 _)
        rw [sweep,ite_eq_right (by omega)]

end RCompress.Container.Activation.Clock

namespace RCompress.Container.Activation.Clock

variable {f : Charge} {q : Pending} {xs : List Mark}

theorem series (mono : Monotone f) (ok : Monotone q.paid) (order : Ordered q.todo)
    (i n : Nat) :
    run f i n q = (List.range' i n).map (answer f q) := by
  induction n generalizing q i with
  | zero => rfl
  | succ n ih =>
    have h := preserve mono ok i q.todo
    have last := stop f i q.paid order
    rw [run,List.range'_succ,List.map_cons]
    dsimp only [settle]
    congr 1
    · exact last.2.symm.trans (h.2 i (Nat.le_refl _))
    · rw [ih h.1 last.1]
      apply List.map_congr_left
      intro j mem
      obtain ⟨_,_,eq⟩ := List.mem_range'.mp mem
      exact h.2 _ (by omega)

theorem answer_eq (f : Charge) (b : Nat) (ok : Ordered xs) (i : Nat) :
    answer f (initial b xs) i = reference f b xs i := by
  have same : arrange (eligible i xs) = eligible i xs := by
    apply List.mergeSort_of_pairwise
    simpa using sorted ok i
  rw [reference,solve,same]
  rfl

theorem queries (mono : Monotone f) (b : Nat) (ok : Ordered xs) (n : Nat) :
    run f 0 n (initial b xs) = (List.range n).map (reference f b xs) := by
  have constant : Monotone (initial b xs).paid := fun _ _ _ => Nat.le_refl _
  rw [series mono constant ok,List.range_eq_range',funext (answer_eq f b ok)]

theorem least (mono : Monotone f) (b : Nat) (xs : List Mark) (i : Nat) :
    Least (Prices f b xs i) (reference f b xs i) := optimal mono _ _

end RCompress.Container.Activation.Clock

namespace RCompress.Container.Activation.Clock.Trials

def order (xs : List Mark) := xs.mergeSort fun a b => a.threshold ≤ b.threshold

def grid (b : Nat) : Nat → List (List Mark)
  | 0 => [[]]
  | n+1 => (grid b n).flatMap fun rest =>
    (List.range 4).flatMap fun lag =>
      (List.range 4).map fun r => Mark.mk (frame b+lag) r::rest

def immediate (xs : List Mark) := xs.map fun x => {x with release := 0}

def delayCase : List Mark := [⟨2,2⟩,⟨3,0⟩]

def fresh (b n : Nat) (xs : List Mark) :=
  (List.range n).map fun i => reference frame b xs i

def agrees (b n : Nat) (xs : List Mark) :=
  let sorted := order xs
  run frame 0 n (initial b sorted) == fresh b n xs

end RCompress.Container.Activation.Clock.Trials
