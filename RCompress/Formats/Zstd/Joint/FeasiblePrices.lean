import RCompress.Formats.Zstd.Joint.PrefixShape
import RCompress.Formats.Zstd.Joint.PriceMaxima

namespace RCompress.Zstd.Joined.Stored.Compact.Context
open Box RCompress.Zstd.Quotient

/-- The all-literal completion cannot use the resolved classes again. -/
def terminal (u : Bool) (i : Nat) (x : Ledger) := (eval u x i 0 i).bits

def Lower (u : Bool) (i : Nat) (x y : Ledger) :=
  terminal u i x ≤ terminal u i y ∧
  (4 ≤ i → x.state.late.done = y.state.late.done) ∧
  ∀ l c p, Active i l c p → (eval u x l c p).le (eval u y l c p)

variable {u : Bool} {i : Nat} {x y z : Ledger}

theorem Lower.refl (u : Bool) (i : Nat) (x : Ledger) : Lower u i x x :=
  ⟨Nat.le_refl _,fun _ => rfl,fun _ _ _ _ => .refl _⟩

theorem Lower.trans (left : Lower u i x y) (right : Lower u i y z) : Lower u i x z :=
  ⟨Nat.le_trans left.1 right.1,fun le => (left.2.1 le).trans (right.2.1 le),
    fun _ _ _ a => (left.2.2 _ _ _ a).trans (right.2.2 _ _ _ a)⟩

theorem from_box (old : Box.Lower u i x y) : Lower u i x y := by
  have plain := old.2 _ (Nat.le_refl _) _ (Nat.zero_le _) _ (Nat.le_refl _)
  refine ⟨Nat.le_trans (Nat.le_add_right ..) plain,fun _ => old.1,?_⟩
  intro l c p h
  obtain ⟨_,hp,_,hl,hc⟩ := bounds h
  exact old.2 _ hl _ hc _ hp

theorem small (tiny : i < 4) : Lower u i x y ↔ terminal u i x ≤ terminal u i y :=
  ⟨And.left,fun pay => ⟨pay,fun yes => (Nat.not_lt_of_ge yes tiny).elim,
    fun _ _ _ a => (Nat.not_lt_of_ge (bounds a).1 tiny).elim⟩⟩

def accept (u : Bool) (i : Nat) (x y : Ledger) :=
  decide (terminal u i x ≤ terminal u i y) &&
    (decide (i < 4) || x.state.late.done == y.state.late.done)

def brute (u : Bool) (i : Nat) (x y : Ledger) :=
  accept u i x y &&
    (List.range (i+1)).all fun l =>
    (List.range (i/3+1)).all fun c =>
    (List.range (i+1)).all fun p =>
      decide (Active i l c p → (eval u x l c p).le (eval u y l c p))

theorem guard : accept u i x y ↔ terminal u i x ≤ terminal u i y ∧
    (4 ≤ i → x.state.late.done = y.state.late.done) := by
  simp only [accept,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  by_cases lt : i < 4
  · simp [lt,Nat.not_le.mpr lt]
  · simp [lt,Nat.le_of_not_gt lt]

theorem exact : brute u i x y ↔ Lower u i x y := by
  simp only [brute,Bool.and_eq_true,guard,List.all_eq_true,List.mem_range,
    Nat.lt_succ_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨pay,status⟩,compare⟩
    refine ⟨pay,status,fun l c p live => ?_⟩
    obtain ⟨_,hp,_,hl,hc⟩ := bounds live
    exact compare l hl c hc p hp live
  · rintro ⟨pay,status,compare⟩
    exact ⟨⟨pay,status⟩,fun l _ c _ p _ => compare l c p⟩

end RCompress.Zstd.Joined.Stored.Compact.Context
