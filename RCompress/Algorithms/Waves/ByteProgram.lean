import RCompress.Pipeline.Waves

namespace RCompress.LZ.Wave

/-- Each operation contributes one byte. The source distance stays
    relative to the destination, even when a token crosses an issue. -/
inductive Op where
  | byte (v : UInt8)
  | back (d : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

def spell : Token → List Op
  | .lit b => [.byte b]
  | .copy d n => List.replicate n (.back d)

def program (ts : List Token) := ts.flatMap spell

def next (h : Bytes) : Op → Option UInt8
  | .byte b => some b
  | .back d => if 0 < d ∧ d ≤ h.length then h[h.length-d]? else none

def execute (h : Bytes) : List Op → Option Bytes
  | [] => some []
  | x::xs => do
    let b ← next h x
    let tail ← execute (h++[b]) xs
    return b::tail

def Legal (p : Limits) (used : Nat) : Token → Prop
  | .lit _ => True
  | .copy d n => Range p d n ∧ 0 < d ∧ d ≤ used

instance (p : Limits) (used : Nat) (t : Token) : Decidable (Legal p used t) := by
  cases t <;> unfold Legal <;> infer_instance

/-- A token preflight, independent of byte values. Never expand a
    length before checking it against available output credit. -/
def check (p : Limits) (used credit : Nat) : List Token → Bool
  | [] => true
  | t::ts => decide (t.size ≤ credit) && decide (Legal p used t) &&
    check p (used+t.size) (credit-t.size) ts

variable {p : Limits} {h out : Bytes} {d n k : Nat} {t : Token} {ts : List Token} {xs : List Op}

theorem spell_size (t : Token) : (spell t).length = t.size := by
  cases t <;> simp [spell,Token.size]

theorem length (ts : List Token) : (program ts).length = (ts.map Token.size).sum := by
  simp [program,List.length_flatMap,spell_size]

theorem append (h : Bytes) (xs ys : List Op) :
    execute h (xs++ys) = do
      let a ← execute h xs
      let b ← execute (h++a) ys
      return a++b := by
  induction xs generalizing h with
  | nil => simp [execute]
  | cons x xs ih =>
    rw [List.cons_append,execute,execute]
    cases next h x with
    | none => rfl
    | some b =>
      simp only [Option.bind_eq_bind,Option.bind_some,ih,Option.bind_assoc,
        List.append_assoc,List.nil_append,Option.pure_def,List.cons_append]

theorem copied (n : Nat) (pos : 0 < d) (fit : d ≤ h.length) :
    execute h (List.replicate n (.back d)) = some (scalar h d n) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,execute,next,ite_eq_left ⟨pos,fit⟩,
      scalar,List.getElem?_eq_getElem (by omega)]
    simp only [Option.bind_eq_bind,Option.bind_some,Option.getD_some]
    rw [ih (by rw [List.length_append,List.length_singleton];omega)]
    rfl

theorem step (valid : Legal p h.length t) : execute h (spell t) = step? p h t := by
  cases t with
  | lit => rfl
  | copy d n =>
    change Range p d n ∧ 0 < d ∧ d ≤ h.length at valid
    rw [step?,ite_eq_left valid]
    exact copied _ valid.2.1 valid.2.2

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

variable {p : Limits} {h out : Bytes} {k : Nat} {t : Token} {ts : List Token} {xs : List Op}

theorem legal : Legal p h.length t ↔ ∃ a, Step p h t a := by
  cases t with
  | lit b => exact ⟨fun _ => ⟨_,rfl⟩,fun _ => trivial⟩
  | copy d n =>
    change (Range p d n ∧ 0 < d ∧ d ≤ h.length) ↔ _
    constructor
    · intro ok
      exact ⟨_,ok.1,scalar_length _ _ _,scalar_spec ok.2.1 ok.2.2⟩
    · rintro ⟨a,range,_,valid⟩
      exact ⟨range,valid.1,valid.2.1⟩

theorem cons (p : Limits) (m k : Nat) (t : Token) (ts : List Token) :
    check p m k (t::ts) ↔ t.size ≤ k ∧ Legal p m t ∧ check p (m+t.size) (k-t.size) ts := by
  simp [check,and_assoc]

theorem enough (ok : Expands p h ts out) (room : out.length ≤ k) :
    check p h.length k ts := by
  induction ok generalizing k with
  | nil => rfl
  | @cons h t ts a b valid _ ih =>
    rw [List.length_append] at room
    have eq := valid.size
    rw [cons,legal]
    refine ⟨by omega,⟨a,valid⟩,?_⟩
    rw [← eq,← List.length_append]
    exact ih (by omega)

theorem accurate (ok : Expands p h ts out) :
    execute h (program ts) = some out := by
  induction ok with
  | nil => rfl
  | @cons h t ts a b valid _ ih =>
    have yes := legal.mpr ⟨_,valid⟩
    change execute h (spell t++program ts) = _
    rw [append,step yes,step_iff.mpr valid]
    simp [ih]

theorem complete (ok : check p h.length k ts) :
    ∃ result, Expands p h ts result ∧ result.length ≤ k := by
  induction ts generalizing h k with
  | nil => exact ⟨_,.nil _,Nat.zero_le _⟩
  | cons t ts ih =>
    obtain ⟨fits,valid,rest⟩ := (cons ..).mp ok
    obtain ⟨a,first⟩ := legal.mp valid
    rw [← first.size,← List.length_append] at rest
    obtain ⟨b,more,small⟩ := ih rest
    refine ⟨_,.cons first more,?_⟩
    rw [List.length_append]
    have := first.size
    omega

theorem preflight : check p h.length k ts ↔ ∃ out, Expands p h ts out ∧ out.length ≤ k :=
  ⟨complete,fun ⟨_,run,room⟩ => enough run room⟩

def scalarRead (p : Limits) (h : Bytes) (credit : Nat) (ts : List Token) : Option Bytes :=
  if check p h.length credit ts then execute h (program ts) else none

theorem accepted : scalarRead p h k ts = some out ↔ Expands p h ts out ∧ out.length ≤ k := by
  constructor
  · rw [scalarRead]
    split
    next ok =>
      obtain ⟨v,run,fit⟩ := complete ok
      rw [accurate run]
      intro e;cases e;exact ⟨run,fit⟩
    next => intro e;contradiction
  · rintro ⟨run,fit⟩
    rw [scalarRead,ite_eq_left (enough run fit),accurate run]

theorem exact (p : Limits) (h : Bytes) (k : Nat) (ts : List Token) :
    scalarRead p h k ts = (decode p h ts).filter (fun out => out.length ≤ k) := by
  apply Option.ext
  intro v
  rw [accepted,Option.filter_eq_some_iff,decode_iff,decide_eq_true_eq]

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

variable {h out : Bytes} {xs : List Op} {i k : Nat} {op : Op} {p : Limits} {ts : List Token}

theorem size (run : execute h xs = some out) : out.length = xs.length := by
  induction xs generalizing h out with
  | nil => cases run;rfl
  | cons x xs ih =>
    rw [execute] at run
    obtain ⟨b,_,later⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨ys,yes,eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    exact congrArg Nat.succ (ih yes)

theorem cursor (run : execute h xs = some out) (atI : xs[i]? = some op) :
    ∃ b, out[i]? = some b ∧ next (h++out.take i) op = some b := by
  induction xs generalizing h out i with
  | nil => cases atI
  | cons x xs ih =>
    rw [execute] at run
    obtain ⟨b,first,later⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨ys,yes,eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    cases i with
    | zero =>
      cases atI
      exact ⟨b,rfl,by simpa using first⟩
    | succ j =>
      obtain ⟨z,read,eq⟩ := ih (i := j) yes atI
      rw [List.append_assoc,List.singleton_append] at eq
      exact ⟨_,read,eq⟩

theorem capacity (ok : check p h.length k ts) :
    ts.length ≤ (program ts).length ∧ (program ts).length ≤ k ∧
    (program ts).length ≤ ts.length * max 1 p.maxLength := by
  obtain ⟨v,run,fit⟩ := complete ok
  rw [← size (accurate run)]
  exact ⟨run.progress,fit,run.bound⟩

def probes (p : Limits) (used credit : Nat) : List Token → Nat
  | [] => 0
  | t::ts =>
    if t.size ≤ credit ∧ Legal p used t then probes p (used+t.size) (credit-t.size) ts + 1
    else 1

theorem work (p : Limits) (m k : Nat) (ts : List Token) :
    probes p m k ts ≤ min ts.length (k+1) := by
  induction ts generalizing m k with
  | nil => simp [probes]
  | cons t ts ih =>
    rw [probes,List.length_cons]
    split
    next yes =>
      have pos : 0 < t.size := by
        have h := yes.2
        cases t with
        | lit => exact Nat.le_refl _
        | copy => exact h.1.2.1
      have := ih (m+t.size) (k-t.size)
      omega
    next => omega

end RCompress.LZ.Wave
