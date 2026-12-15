import RCompress.Formats.Container.RunTransfer
import RCompress.Experiments.Archive
import RCompress.Experiments.DirectoryInputs

namespace RCompress.Container.Transport

def inherits : Codec → Bool
  | .keep _ => true
  | _ => false

/-- The first nonpadding record determines whether this suffix needs
    a predecessor decoder. Empty suffixes need no predecessor. -/
def barrier : List Located → Bool
  | [] => false
  | a::xs => match a.chunk.value with
    | .padding _ => barrier xs
    | .content h _ _ => inherits h.codec
    | _ => false

def endAt (m : Machine) (k : Nat) : Option (Archive × Nat) :=
  if m.finished then some (m.exported,k) else none

def consume (p : Policy) (s : Brotli.Standard) (m : Machine) (k : Nat)
    (xs : List Located) : Option (Archive × Nat) :=
  (execute p s m k xs).bind fun (t,j) => endAt t j

variable (p : Policy) (s : Brotli.Standard) (m : Machine) (k : Nat)

theorem fresh (pos : Nat) (h : Header) (raw input : Bytes) (next : inherits h.codec = false) :
    transition p s m k pos (.content h raw input) =
      if stopped m.live then transition p s m.halt k pos (.content h raw input) else none := by
  obtain ⟨kind,c⟩ := h
  cases e : stopped m.live <;> cases c <;>
    simp [inherits,transition,decodeItem,Machine.halt,connect,e,show stopped none = true from rfl] at next ⊢

theorem blocked (pos : Nat) (h : Header) (raw input : Bytes) (need : inherits h.codec) :
    transition p s m.halt k pos (.content h raw input) = none := by
  obtain ⟨kind,c⟩ := h
  cases c <;> simp [inherits,transition,decodeItem,Machine.halt,connect] at need ⊢

theorem first (a : Located) (xs : List Located) :
    consume p s m k (a::xs) =
      (transition p s m k a.offset a.chunk.value).bind (fun (t,j) => consume p s t j xs) := by
  rw [consume,execute,Option.bind_eq_bind,Option.bind_assoc]
  rfl

theorem final (m : Machine) (k : Nat) :
    endAt m k = if stopped m.live then endAt m.halt k else none := by
  cases eq : stopped m.live <;>
    simp [endAt,Machine.finished,Machine.halt,eq,show stopped none = true from rfl,Machine.exported]

end RCompress.Container.Transport

namespace RCompress.Container.Transport

variable (p : Policy) (s : Brotli.Standard) (m : Machine) (k : Nat)

theorem closeGap (xs : List Located) :
    (if stopped m.live then consume p s m.halt k xs else none) =
      if barrier xs then none else consume p s m k xs := by
  induction xs with
  | nil => exact (final m k).symm
  | cons a xs ih =>
    rw [first,first,barrier]
    cases h : a.chunk.value with
    | padding => exact ih
    | directory | footer =>
      cases e : stopped m.live <;>
        simp [transition,Machine.halt,e,show stopped none = true from rfl]
    | content header raw input =>
      cases c : inherits header.codec with
      | true =>
        rw [blocked _ _ _ _ _ _ _ _ c]
        cases stopped m.live <;> simp [c]
      | false =>
        rw [fresh p s m k _ _ _ _ c]
        cases stopped m.live <;> simp [c]

theorem append (xs ys : List Located) :
    consume p s m k (xs++ys) =
      (execute p s m k xs).bind (fun (t,j) => consume p s t j ys) := by
  rw [consume,execute_append,Option.bind_assoc]
  rfl

theorem directory {a : Located} {d : Directory} (eq : a.chunk.value = .directory d)
    (rest : List Located) :
    consume p s m k (a::rest) =
      if barrier rest then none else consume p s m k rest := by
  rw [← closeGap,first,eq,transition]
  split <;> rfl

theorem foot {a : Located} {f : Footer} (eq : a.chunk.value = .footer f)
    (xs : List Located) :
    consume p s m k (xs++[a]) = consume p s m k xs := by
  have step (t : Machine) (j : Nat) : consume p s t j [a] = endAt t j := by
    rw [first,eq,transition,final t j]
    split <;> rfl
  rw [append]
  have same : (fun r : Machine × Nat => consume p s r.1 r.2 [a]) =
      (fun r => endAt r.1 r.2) := funext fun _ => step _ _
  exact congrArg ((execute p s m k xs).bind) same

end RCompress.Container.Transport

namespace RCompress.Container.Transport

variable (p : Policy) (s : Brotli.Standard) (k : Nat)

theorem cuts (xs ys : List Located) {a b : Located} {d : Directory} {f : Footer}
    (dir : a.chunk.value = .directory d) (last : b.chunk.value = .footer f) :
    finish p s k (xs++a::(ys++[b])) =
      if barrier ys then none else finish p s k (xs++ys) := by
  have eq (cs : List Located) : finish p s k cs = consume p s {} k cs := rfl
  rw [eq,eq,← List.cons_append,← List.append_assoc,foot _ _ _ _ last,append,append]
  cases execute p s {} k xs with
  | none => cases barrier ys <;> rfl
  | some pair => cases pair;exact directory _ _ _ _ dir ys

theorem barrier_map (g : Nat → Nat) (xs : List Located) :
    barrier (xs.map (located g)) = barrier xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,barrier,barrier]
    change (match piece g a.chunk.value with
      | .padding _ => barrier (xs.map (located g))
      | .content h _ _ => inherits h.codec
      | _ => false) = _
    cases a.chunk.value with
    | padding => exact ih
    | content h _ _ => change inherits (codec g h.codec) = inherits h.codec;cases h.codec <;> rfl
    | _ => rfl

theorem transferred {g : Nat → Nat} (order : Ordered g) (xs ys : List Located)
    {a b : Located} {d : Directory} {f : Footer}
    (dir : a.chunk.value = .directory d) (last : b.chunk.value = .footer f) :
    finish p s k (xs.map (located g)++a::(ys.map (located g)++[b])) =
      if barrier ys then none else (finish p s k (xs++ys)).map (publish g) := by
  rw [cuts p s k _ _ dir last,barrier_map,← List.map_append,finish_eq order]

end RCompress.Container.Transport
