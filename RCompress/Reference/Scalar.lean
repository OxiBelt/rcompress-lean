import RCompress.Spec.LZ

namespace RCompress.LZ
variable {p : Limits} {h out : Bytes} {d n : Nat} {t : Token} {ts : List Token}

/-- Reference replay. Callers check the initial distance before entering.
    The fallback of getD is unreachable under those checks. -/
def scalar (h : Bytes) (d : Nat) : Nat → Bytes
  | 0 => []
  | n + 1 =>
    let b := h[h.length - d]?.getD 0
    b :: scalar (h ++ [b]) d n

@[simp] theorem scalar_length (h : Bytes) (d n : Nat) :
    (scalar h d n).length = n := by
  induction n generalizing h <;> simp [scalar, *]

theorem copy_cons {x : UInt8} :
    Copy h d (x :: out) ↔
      0 < d ∧ d ≤ h.length ∧ h[h.length - d]? = some x ∧ Copy (h ++ [x]) d out := by
  constructor
  · rintro ⟨hd, hv, f⟩
    refine ⟨hd, hv, ?_, hd, by simp; omega, ?_⟩
    · have e := f 0 (by simp)
      rw [Nat.add_zero, List.getElem?_append_left (by omega)] at e
      exact e.symm
    · intro i hi
      have e := f (i+1) (by simpa)
      rw [List.getElem?_cons_succ] at e
      rw [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton,
        show h.length + 1 - d + i = h.length - d + (i+1) by omega]
      exact e
  · rintro ⟨hd, hv, eq, _, _, f⟩
    refine ⟨hd, hv, ?_⟩
    rintro (_|i) hi
    · rw [Nat.add_zero, List.getElem?_append_left (by omega), eq]
      rfl
    · have e := f i (by simpa using hi)
      rw [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton,
        show h.length + 1 - d + i = h.length - d + (i+1) by omega] at e
      exact e

theorem scalar_spec (hd : 0 < d) (hv : d ≤ h.length) :
    Copy h d (scalar h d n) := by
  induction n generalizing h with
  | zero => exact ⟨hd, hv, fun i hi => by simp [scalar] at hi⟩
  | succ n ih =>
    rw [scalar, copy_cons]
    refine ⟨hd, hv, ?_, ih (by simp; omega)⟩
    simp [List.getElem?_eq_getElem (show h.length - d < h.length by omega)]

theorem Copy.unique (c : Copy h d out) : out = scalar h d out.length := by
  induction out generalizing h with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_, _, eq, tail⟩ := copy_cons.mp c
    simp only [List.length_cons, scalar, eq, Option.getD_some]
    exact congrArg (x :: ·) (ih tail)

def step? (p : Limits) (h : Bytes) : Token → Option Bytes
  | .lit b => some [b]
  | .copy d n =>
    if Range p d n ∧ 0 < d ∧ d ≤ h.length then some (scalar h d n) else none

theorem step_iff : step? p h t = some out ↔ Step p h t out := by
  cases t with
  | lit b => simp [Step, step?, eq_comm]
  | copy d n =>
    simp only [Step, step?]
    constructor
    · split
      next ok =>
        rintro eq
        cases eq
        exact ⟨ok.1, scalar_length .., scalar_spec ok.2.1 ok.2.2⟩
      next => simp
    · rintro ⟨r, len, c⟩
      rw [ite_eq_left ⟨r, c.1, c.2.1⟩, ← len, ← c.unique]

/-- A total small-instance evaluator. Uses unbounded mathematical history. -/
def decode (p : Limits) (h : Bytes) : List Token → Option Bytes
  | [] => some []
  | t :: ts => do
    let a ← step? p h t
    let b ← decode p (h ++ a) ts
    return a ++ b

theorem decode_iff : decode p h ts = some out ↔ Expands p h ts out := by
  induction ts generalizing h out with
  | nil => simp [decode, eq_comm]
  | cons t ts ih =>
    simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, step_iff, ih, expands_cons]
    constructor
    · rintro ⟨a, ha, b, hb, eq⟩
      exact ⟨a, b, ha, hb, eq.symm⟩
    · rintro ⟨a, b, ha, hb, eq⟩
      exact ⟨a, ha, b, hb, eq.symm⟩

theorem Expands.unique {b : Bytes} (x : Expands p h ts out) (y : Expands p h ts b) :
    out = b :=
  Option.some.inj ((decode_iff.mpr x).symm.trans (decode_iff.mpr y))

theorem literal_roundtrip (p : Limits) (h a : Bytes) :
    decode p h (a.map Token.lit) = some a :=
  decode_iff.mpr (literals ..)

end RCompress.LZ
