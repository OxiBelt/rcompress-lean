import RCompress.Formats.Deflate.DetachWalk

namespace RCompress.Deflate.Detach

structure Charge where
  reads : Nat
  emitted : Nat
  extra : Nat
  deriving Repr, BEq, DecidableEq

def zero : Charge := ⟨0,0,0⟩

def charge (b : Nat) : LZ.Token → Charge
  | .lit _ => zero
  | .copy d n =>
    if d ≤ b then zero else
      let e := borrowed b d n
      if 3 ≤ n-e then ⟨e,e,e⟩ else ⟨e,n,n-1⟩

def meter : Nat → List LZ.Token → Charge
  | _, [] => zero
  | b, t::ts =>
    if 32768 ≤ b then zero
    else
      let c := charge b t
      let r := meter (b+t.size) ts
      ⟨c.reads+r.reads,c.emitted+r.emitted,c.extra+r.extra⟩

variable {h g x : Bytes} {t : LZ.Token} {ts : List LZ.Token} {d n : Nat}

theorem bound (b : Nat) (valid : LZ.Step limits h t x) :
    let c := charge b t
    c.reads ≤ min t.size (32768-b) ∧ c.emitted ≤ min t.size (32770-b) ∧
    258*c.extra ≤ 257*min t.size (32770-b) := by
  cases t with
  | lit => simp [charge,zero]
  | copy d n =>
    have r : d ≤ 32768 ∧ 0 < n ∧ 3 ≤ n ∧ n ≤ 258 := valid.1
    simp only [charge,borrowed,LZ.Token.size]
    split
    next => simp [zero]
    next => by_cases e : 3 ≤ n-min n (d-b) <;> simp only [e,↓reduceIte] <;> omega

theorem budget (valid : LZ.Expands limits h ts x) (b : Nat) :
    let s := meter b ts
    s.reads ≤ 32768-b ∧ s.emitted ≤ 32770-b ∧ 258*s.extra ≤ 257*(32770-b) := by
  induction valid generalizing b with
  | nil => simp [meter,zero]
  | @cons h t ts x y step _ ih =>
    have here := bound b step
    have later := ih (b+t.size)
    simp only [meter]
    split
    next => simp [zero]
    next => dsimp only;omega

theorem total (valid : LZ.Expands limits h ts x) :
    let s := meter 0 ts
    s.reads ≤ 32768 ∧ s.emitted ≤ 32770 ∧ s.extra ≤ 32642 := by
  have := budget valid 0
  dsimp only;omega

end RCompress.Deflate.Detach
