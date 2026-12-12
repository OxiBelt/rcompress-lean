import Init

namespace RCompress.Brotli.MTF

def promote (s : Nat) (order : List Nat) := s :: order.erase s

def encode (order : List Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => order.idxOf x :: encode (promote x order) xs

def decode (order : List Nat) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs => do
    let v ← order[x]?
    let ys ← decode (promote v order) xs
    return v :: ys

theorem perm {x : Nat} {order : List Nat} (mem : x ∈ order) : order.Perm (promote x order) :=
  List.perm_cons_erase mem

theorem roundtrip {order xs : List Nat} (ok : ∀ x ∈ xs, x ∈ order) :
    decode order (encode order xs) = some xs := by
  induction xs generalizing order with
  | nil => rfl
  | cons x xs ih =>
    have top := ok x (List.mem_cons_self ..)
    have index := List.idxOf_lt_length_of_mem top
    have tail := ih (order := promote x order)
      fun y hy => (perm top).mem_iff.mp (ok y (List.mem_cons_of_mem _ hy))
    simp only [encode,decode,List.getElem?_eq_getElem index,List.getElem_idxOf index,
      Option.bind_eq_bind,Option.bind_some,tail,Option.pure_def]

theorem bounded {order xs ys : List Nat} (got : decode order xs = some ys) :
    ys.length = xs.length ∧ ∀ y ∈ ys, y ∈ order := by
  induction xs generalizing order ys with
  | nil => cases got; simp
  | cons x xs ih =>
    rw [decode] at got
    obtain ⟨v,hit,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨out,rest,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    have mem := List.mem_of_getElem? hit
    obtain ⟨len,all⟩ := ih rest
    refine ⟨by simp [len],?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact mem
    · exact (perm mem).mem_iff.mpr (all _ h)

/-- Index zero preserves the order. A zero-run can be materialized
    directly from the head without executing a promotion per entry. -/
theorem zero_run (x : Nat) (tail rest : List Nat) (n : Nat) :
    decode (x :: tail) (List.replicate n 0 ++ rest) =
      (decode (x :: tail) rest).map (List.replicate n x ++ ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,decode]
    simp only [List.getElem?_cons_zero,Option.bind_eq_bind,Option.bind_some,promote,
      List.erase_cons_head,ih]
    cases decode (x :: tail) rest <;> simp [List.replicate_succ]

/-- (index, multiplicity) entries. Wire runs have index zero. Other
    indices occur singly. Reject any unsupported compact entry. -/
def replay (order : List Nat) : List (Nat × Nat) → Option (List Nat)
  | [] => some []
  | (x,n) :: xs =>
    if x = 0 then
      match order with
      | [] => if n = 0 then replay [] xs else none
      | head :: rest => (replay (head :: rest) xs).map (List.replicate n head ++ ·)
    else if n = 1 then do
      let v ← order[x]?
      let tail ← replay (promote v order) xs
      return v :: tail
    else none

def expand (runs : List (Nat × Nat)) := runs.flatMap fun (x,n) => List.replicate n x

theorem fused (order : List Nat) (runs : List (Nat × Nat))
    (ok : ∀ r ∈ runs, r.1 = 0 ∨ r.2 = 1) :
    replay order runs = decode order (expand runs) := by
  induction runs generalizing order with
  | nil => rfl
  | cons r rs ih =>
    have shape := ok r (by simp)
    have next := ih (ok := fun s h => ok s (by simp [h]))
    obtain ⟨x,n⟩ := r
    rw [replay.eq_def,show expand ((x,n)::rs) = List.replicate n x ++ expand rs by rfl]
    rcases shape with eq | eq
    · change x = 0 at eq
      subst x
      cases order with
      | nil => cases n <;> simp [List.replicate_succ,decode,next]
      | cons => simp [zero_run,next]
    · change n = 1 at eq
      subst n
      by_cases z : x = 0
      · subst x
        cases order with
        | nil => rfl
        | cons => simp only [zero_run,next,↓reduceIte]
      · simp only [z,↓reduceIte,List.replicate_succ,List.replicate_zero,List.cons_append,
          List.nil_append,decode,next]

end RCompress.Brotli.MTF
