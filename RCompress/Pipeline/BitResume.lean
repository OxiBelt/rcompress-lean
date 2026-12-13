import RCompress.Algorithms.BitDrain

namespace RCompress.Wire.Machine
variable {σ α : Type}

structure Cursor (σ : Type) where
  state : σ
  pending : Bits := []

def Ready (m : Machine σ α) (c : Cursor σ) :=
  m.done c.state = false ∧ m.read c.state c.pending = none ∧ c.pending.length < m.bound c.state

inductive Result (σ α : Type) where
  | bad
  | more (out : List α) (cursor : Cursor σ)
  | done (out : List α) (tail : Bytes)

def Result.add (xs : List α) : Result σ α → Result σ α
  | .bad => .bad
  | .more out c => .more (xs++out) c
  | .done out tail => .done (xs++out) tail

def Result.follow (next : Cursor σ → Bytes → Result σ α) (ys : Bytes) :
    Result σ α → Result σ α
  | .bad => .bad
  | .more out c => Result.add out (next c ys)
  | .done out tail => .done out (tail++ys)

def finish (m : Machine σ α) (v : Batch σ α) : Result σ α :=
  if m.done v.state then .done v.output (byteTail v.rest)
  else if v.rest.length < m.bound v.state then .more v.output ⟨v.state,v.rest⟩
  else .bad

def reference (m : Machine σ α) (c : Cursor σ) (xs : Bytes) :=
  m.finish (m.drain c.state (c.pending ++ unpack xs))

variable {m : Machine σ α} {s : σ} {bs : Bits} {c c' : Cursor σ} {xs ys : Bytes}
  {out : List α}

theorem Result.add_nil (r : Result σ α) : r.add [] = r := by cases r <;> simp [add]

theorem Result.assoc (r : Result σ α) (a b : List α) :
    (r.add b).add a = r.add (a++b) := by cases r <;> simp [add,List.append_assoc]

theorem add_eq (m : Machine σ α) (v : Batch σ α) (xs : List α) :
    m.finish (v.prepend xs) = (m.finish v).add xs := by
  by_cases done : m.done v.state = true
  · simp [finish,done,Batch.prepend,Result.add]
  by_cases small : v.rest.length < m.bound v.state <;>
    simp [finish,done,small,Batch.prepend,Result.add]

theorem tail_append (rest : Bits) (xs : Bytes) :
    byteTail (rest++unpack xs) = byteTail rest ++ xs := by
  obtain ⟨pad,short,eq⟩ := byteTail_spec rest
  conv => lhs;rw [eq,List.append_assoc,← unpack_append,byteTail_append short]

theorem start (live : m.done s = false) (pos : 0 < m.bound s) :
    m.Ready ⟨s,[]⟩ := by
  refine ⟨live,?_,pos⟩
  cases hit : m.read s [] with
  | none => rfl
  | some res =>
    obtain ⟨a,rest⟩ := res
    have := shrink hit;contradiction

theorem empty (ok : m.Ready c) : m.reference c [] = .more [] c := by
  simp [reference,no_read ok.2.1,finish,ok.1,ok.2.2]

theorem waiting (hit : m.reference c xs = .more out c') : m.Ready c' := by
  have stop := (m.drained c.state (c.pending ++ unpack xs)).1
  rw [reference,finish] at hit
  split at hit
  · contradiction
  next open_ =>
    split at hit
    next short =>
      cases hit
      exact ⟨Bool.eq_false_iff.mpr open_,stop,short⟩
    next => contradiction

theorem resume (m : Machine σ α) (c : Cursor σ) (xs ys : Bytes) :
    m.reference c (xs++ys) = (m.reference c xs).follow m.reference ys := by
  let v := m.drain c.state (c.pending++unpack xs)
  have stall : m.read v.state v.rest = none := (m.drained ..).1
  rw [reference,unpack_append,← List.append_assoc,concatenated]
  change m.finish (Batch.prepend v.output (m.drain v.state (v.rest++unpack ys))) =
    Result.follow m.reference ys (m.finish v)
  conv => rhs;arg 3;rw [finish]
  split
  next done =>
    rw [no_read (terminal done _)]
    simp [finish,Batch.prepend,Result.follow,done,tail_append]
  next live =>
    split
    next small => rw [add_eq];rfl
    next big =>
      have miss := blocked stall (Nat.le_of_not_gt big) (unpack ys)
      have full : ¬ (v.rest++unpack ys).length < m.bound v.state := by
        rw [List.length_append];omega
      rw [no_read miss]
      simp only [finish,live,full,Batch.prepend,Result.follow,Bool.false_eq_true,↓reduceIte]

end RCompress.Wire.Machine
