import RCompress.Formats.Zstd.Joint.ResidualLedger
import RCompress.Oracle.Paths

namespace RCompress.Zstd.Joined.Stored.Compact.Context
open LZ

structure Totals where
  lit : Nat
  seq : Nat
  run : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def Active (i l c p : Nat) := 0 < c ∧ p < l ∧ l+3*c ≤ i

instance (i l c p : Nat) : Decidable (Active i l c p) := by unfold Active;infer_instance

def Feasible (i : Nat) (z : Totals) :=
  z = ⟨i,0,i⟩ ∨ Active i z.lit z.seq z.run

instance (i : Nat) (z : Totals) : Decidable (Feasible i z) := by unfold Feasible;infer_instance

def advance (x : Totals) : Token → Totals
  | .lit _ => ⟨x.lit+1,x.seq,x.run+1⟩
  | .copy .. => ⟨x.lit,x.seq+1,0⟩

def shape (ts : List Token) := ts.foldl advance ⟨0,0,0⟩

variable {i l c p n : Nat}

theorem bounds (h : Active i l c p) :
    4 ≤ i ∧ p ≤ i ∧ 1 ≤ l ∧ l ≤ i ∧ c ≤ i/3 := by
  unfold Active at h;omega

theorem grow (h : Active i l c p) : Active (i+1) (l+1) c (p+1) := by
  unfold Active at *;omega

theorem reset (h : Active i l c p) (len : 3 ≤ n) : Active (i+n) l (c+1) 0 := by
  unfold Active at *;omega

theorem first (start : 0 < i) (len : 3 ≤ n) : Active (i+n) i 1 0 := by
  unfold Active;omega

theorem preserved {x : Totals} {h v : Bytes} {t : Token}
    (start : Feasible h.length x) (ok : Step Group.limits h t v) :
    Feasible (h++v).length (advance x t) := by
  rw [List.length_append,ok.size]
  cases t with
  | lit b =>
    rcases start with eq|live
    · subst x;exact .inl rfl
    · exact .inr (grow live)
  | copy d n =>
    have low : 3 ≤ n := ok.1.2.2.1
    rcases start with eq|live
    · subst x;exact .inr (first (Nat.lt_of_lt_of_le ok.2.2.1 ok.2.2.2.1) low)
    · exact .inr (reset live low)

theorem append {x : Totals} {h v : Bytes} {ts : List Token}
    (ok : Expands Group.limits h ts v) (start : Feasible h.length x) :
    Feasible (h++v).length (ts.foldl advance x) := by
  induction ok generalizing x with
  | nil => rw [List.append_nil];exact start
  | cons head tail ih =>
    rw [← List.append_assoc,List.foldl_cons]
    exact ih (preserved start head)

theorem required {v : Bytes} {ts : List Token} (ok : Expands Group.limits [] ts v) :
    Feasible v.length (shape ts) :=
  append ok (.inl rfl)

theorem counters (x : Totals) (ts : List Token) :
    (ts.foldl advance x).lit = x.lit + (Group.pool ts).length ∧
    (ts.foldl advance x).seq = x.seq + count ts := by
  induction ts generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    rw [List.foldl_cons,(ih (advance x t)).1,(ih (advance x t)).2,lit_grows,seq_grows]
    cases t <;> simp only [advance,dl,ds] <;> omega

theorem run_cap (x : Totals) (ts : List Token) :
    (ts.foldl advance x).run ≤ x.run+ts.length := by
  induction ts generalizing x with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [List.foldl_cons,List.length_cons]
    have := ih (advance x t)
    cases t <;> simp only [advance] at * <;> omega

def literal : Token → Bool
  | .lit _ => true
  | .copy .. => false

theorem trailing (ts : List Token) :
    (shape ts).run = (ts.reverse.takeWhile literal).length := by
  rw [← List.reverse_reverse ts]
  generalize ts.reverse = xs
  rw [List.reverse_reverse]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,shape,List.foldl_append,List.foldl_cons,List.foldl_nil,← shape,
      List.takeWhile_cons]
    cases x <;> simp [literal,advance,ih]

end RCompress.Zstd.Joined.Stored.Compact.Context
