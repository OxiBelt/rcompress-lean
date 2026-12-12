import RCompress.Core.ByteGrammar

namespace RCompress.Wire.ByteGrammar

variable {α β : Type} {x : α} {y : β} {p : ByteGrammar α} {f : α → ByteGrammar β}
  {xs ys : Bytes} {vs : List α} {n : Nat}

@[simp] theorem pure_iff {a : α} : (pure a : ByteGrammar α).accepts x xs ↔ x = a ∧ xs = [] :=
  Iff.rfl

theorem bind_iff : (p >>= f).accepts y xs ↔
    ∃ a u v, p.accepts a u ∧ (f a).accepts y v ∧ xs = u ++ v := Iff.rfl

@[simp] theorem reject_iff : (reject : ByteGrammar α).accepts x xs ↔ False := Iff.rfl

@[simp] theorem require_iff {v : Option α} :
    (requireSome v).accepts x xs ↔ v = some x ∧ xs = [] := by
  cases v <;> simp [requireSome,eq_comm]

theorem require_bind {v : Option α} : (requireSome v >>= f).accepts y xs ↔
    ∃ a, v = some a ∧ (f a).accepts y xs := by
  simp [bind_iff]
  grind

theorem check_bind {v : Prop} [Decidable v] {q : Unit → ByteGrammar α} :
    (check v >>= q).accepts x xs ↔ v ∧ (q ()).accepts x xs := by
  simp [bind_iff,show ∀ a : Unit, a = () from fun _ => rfl]
  grind

theorem bind_pure {f : α → β} :
    (p >>= fun a => pure (f a)).accepts y xs ↔ ∃ a, p.accepts a xs ∧ y = f a := by
  simp [bind_iff]
  grind

@[simp] theorem tag_iff {word : Bytes} :
    (magic word).accepts () xs ↔ xs = word := by
  simp [magic,bind_iff,take]
  grind

theorem u8_put (lt : n < 256) : u8.accepts n [UInt8.ofNat n] := ⟨lt,rfl⟩

theorem put_bytes (xs : Bytes) : (take xs.length).accepts xs xs := ⟨rfl,rfl⟩

theorem put_le {w : Nat} (fit : n < 2^(8*w)) : (le w).accepts n (little w n) :=
  leField_iff.mpr ⟨fit,rfl⟩

inductive Sequence (p : ByteGrammar α) : List α → Bytes → Prop where
  | nil : Sequence p [] []
  | cons {x a vs b} : p.accepts x a → Sequence p vs b → Sequence p (x::vs) (a ++ b)

theorem Sequence.serial {put : α → Bytes} (h : ∀ a ∈ vs, p.accepts a (put a)) :
    Sequence p vs (vs.flatMap put) := by
  induction vs with
  | nil => exact .nil
  | cons x vs ih => exact .cons (h _ (by simp)) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem Sequence.minimum (h : Sequence p vs xs)
    (size : ∀ v bs, p.accepts v bs → n ≤ bs.length) : vs.length*n ≤ xs.length := by
  induction h with
  | nil => simp
  | cons hit _ ih =>
    have := size _ _ hit
    rw [List.length_cons,List.length_append,Nat.succ_mul]
    omega

def many (g : ByteGrammar α) : Nat → ByteGrammar (List α)
  | 0 => pure []
  | k+1 => do
    let v ← g
    let rest ← many g k
    return v::rest

theorem many_iff : (many p n).accepts vs xs ↔ vs.length = n ∧ Sequence p vs xs := by
  induction n generalizing xs vs with
  | zero =>
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,.nil⟩
    · rintro ⟨size,h⟩; cases h <;> simp_all [many]
  | succ n ih =>
    rw [many,bind_iff]
    constructor
    · rintro ⟨x,u,v,h,more,rfl⟩
      obtain ⟨rest,tail,rfl⟩ := bind_pure.mp more
      obtain ⟨size,ok⟩ := ih.mp tail
      exact ⟨by simp [size],.cons h ok⟩
    · rintro ⟨size,h⟩
      cases h with
      | nil => contradiction
      | cons first rest =>
        exact ⟨_,_,_,first,bind_pure.mpr ⟨_,ih.mpr ⟨Nat.succ.inj size,rest⟩,rfl⟩,rfl⟩

theorem many_put {put : α → Bytes} (h : ∀ a ∈ vs, p.accepts a (put a)) :
    (many p vs.length).accepts vs (vs.flatMap put) := many_iff.mpr ⟨rfl,.serial h⟩

def counted (g : ByteGrammar α) (limit : Nat) : ByteGrammar (List α) := do
  let count ← u8
  if count ≤ limit then many g count else reject

theorem counted_iff {limit : Nat} : (counted p limit).accepts vs xs ↔
    vs.length ≤ limit ∧ vs.length < 256 ∧
      ∃ data, Sequence p vs data ∧ xs = UInt8.ofNat vs.length :: data := by
  rw [counted,bind_iff]
  constructor
  · rintro ⟨c,_,tail,⟨small,rfl⟩,ok,rfl⟩
    split at ok
    next bound =>
      obtain ⟨rfl,seq⟩ := many_iff.mp ok
      exact ⟨bound,small,_,seq,rfl⟩
    next => contradiction
  · rintro ⟨le,lt,_,ok,rfl⟩
    exact ⟨_,_,_,u8_put lt,by simp only [le,↓reduceIte];exact many_iff.mpr ⟨rfl,ok⟩,rfl⟩

end RCompress.Wire.ByteGrammar
