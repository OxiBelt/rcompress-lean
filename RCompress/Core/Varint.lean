import RCompress.Core.ByteGrammar

/-! RFC 9841 §4. Redundant high zero groups are legal within the
    nine-byte cap. The encoder selects a shortest representative. -/
namespace RCompress.Wire.Varint

inductive Spells : Nat → Bytes → Prop where
  | stop (b : UInt8) : b.toNat < 128 → Spells b.toNat [b]
  | more {x bs} (b : UInt8) : 128 ≤ b.toNat → Spells x bs →
      Spells (b.toNat-128 + 128*x) (b::bs)

def read : Nat → Bytes → Option (Nat × Nat × Bytes)
  | 0, _ | _, [] => none
  | k+1,b::r =>
    if b.toNat < 128 then some (b.toNat,1,r)
    else do
      let (x,n,tail) ← read k r
      return (b.toNat-128 + 128*x,n+1,tail)

variable {x n k : Nat} {xs tail : Bytes}

theorem read_iff : read k xs = some (x,n,tail) ↔
    ∃ a, (Spells x a ∧ a.length ≤ k) ∧ a.length = n ∧ xs = a ++ tail := by
  induction k generalizing xs x n with
  | zero =>
    constructor
    · intro h;contradiction
    · rintro ⟨_,⟨s,le⟩,_,_⟩
      cases s <;> simp at le
  | succ k ih =>
    constructor
    · intro h
      cases xs with
      | nil => contradiction
      | cons b r =>
        rw [read] at h
        split at h
        next small => cases h;exact ⟨_,⟨.stop b small,by simp⟩,rfl,rfl⟩
        next large =>
          obtain ⟨⟨q,l,t⟩,recHit,eq⟩ := Option.bind_eq_some_iff.mp h
          cases eq
          obtain ⟨_,⟨s,le⟩,rfl,rfl⟩ := ih.mp recHit
          exact ⟨_,⟨.more b (by omega) s,Nat.succ_le_succ le⟩,rfl,rfl⟩
    · rintro ⟨_,⟨s,le⟩,rfl,rfl⟩
      cases s with
      | stop b small => simp [read,small]
      | @more v a b large sub =>
        rw [List.length_cons] at le
        have hit : read k (a ++ tail) = some (v,a.length,tail) := ih.mpr ⟨_,⟨sub,by omega⟩,rfl,rfl⟩
        simp [read,Nat.not_lt_of_ge large,hit]

def field : ByteGrammar Nat where
  accepts x bs := Spells x bs ∧ bs.length ≤ 9
  run := read 9
  correct := fun _ _ _ _ => read_iff

theorem Spells.bounds (h : Spells x xs) : 0 < xs.length ∧ x < 128^xs.length := by
  induction h with
  | stop _ small => exact ⟨by simp,by simpa using small⟩
  | @more v a b _ _ ih =>
    have := b.toNat_lt
    rw [List.length_cons,Nat.pow_succ]
    omega

theorem bound (h : field.accepts x xs) : x < 2^63 ∧ 0 < xs.length ∧ xs.length ≤ 9 := by
  obtain ⟨pos,lt⟩ := h.1.bounds
  exact ⟨Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide : 0 < 128) h.2),pos,h.2⟩

def put (x : Nat) : Bytes :=
  if x < 128 then [UInt8.ofNat x]
  else UInt8.ofNat (128+x%128) :: put (x/128)
termination_by x
decreasing_by omega

theorem put_spec (x : Nat) : Spells x (put x) := by
  rw [put]
  split
  next small =>
    have e : (UInt8.ofNat x).toNat = x := by rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    have s := Spells.stop (UInt8.ofNat x) (by omega)
    rwa [e] at s
  next big =>
    let b := UInt8.ofNat (128+x%128)
    have e : b.toNat = 128+x%128 := by
      unfold b;rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    have s := Spells.more b (by omega) (put_spec (x/128))
    rwa [show b.toNat-128+128*(x/128) = x by omega] at s
termination_by x
decreasing_by omega

theorem size_iff : (put x).length ≤ k ↔ 0 < k ∧ x < 128^k := by
  induction k generalizing x with
  | zero => have := (put_spec x).bounds.1;omega
  | succ k ih =>
    rw [put,Nat.pow_succ]
    split
    next small =>
      have : 0 < 128^k := Nat.pow_pos (by decide)
      rw [List.length_singleton]
      omega
    next =>
      rw [List.length_cons,Nat.succ_le_succ_iff,ih,Nat.div_lt_iff_lt_mul (by decide)]
      cases k <;> simp <;> omega

theorem shortest (s : Spells x xs) : (put x).length ≤ xs.length := size_iff.mpr s.bounds

theorem accepts_put (ok : x < 2^63) : field.accepts x (put x) :=
  ⟨put_spec _,size_iff.mpr ⟨by decide,ok⟩⟩

theorem put_read (ok : x < 2^63) (r : Bytes) :
    field.run (put x ++ r) = some (x,(put x).length,r) := ByteGrammar.emit (accepts_put ok) _

def reverseRead (xs : Bytes) : Option (Bytes × Nat) := do
  let (x,_,rest) ← field.run xs.reverse
  return (rest.reverse,x)

theorem reverse_iff : reverseRead xs = some (tail,x) ↔
    ∃ a, field.accepts x a ∧ xs = tail ++ a.reverse := by
  constructor
  · intro e
    obtain ⟨⟨v,n,r⟩,h,eq⟩ := Option.bind_eq_some_iff.mp e
    cases eq
    obtain ⟨a,s,_,eq⟩ := ByteGrammar.run_iff.mp h
    exact ⟨a,s,by simpa using congrArg List.reverse eq⟩
  · rintro ⟨a,h,rfl⟩
    simp [reverseRead,ByteGrammar.emit h]

end RCompress.Wire.Varint
