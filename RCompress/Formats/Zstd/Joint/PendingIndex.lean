import RCompress.Formats.Zstd.Joint.PendingBands

namespace RCompress.Zstd.Joined.Pending.Bands
open RCompress.Zstd.Quotient

/-- Include both lists without sorting, de-duplication or a proof of coverage at run time. -/
def points (i : Nat) (x y : Late) :=
  (0 :: (cutSet x ++ cutSet y)).filter (fun q => decide (q ≤ i))

variable {p q i : Nat} {x y : Ledger}

theorem cost (i : Nat) (x y : Late) : (points i x y).length ≤ 73 := by
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [List.length_cons,List.length_append]
  have := size x
  have := size y
  omega

theorem within {x y : Late} (hit : q ∈ points i x y) : q ≤ i :=
  of_decide_eq_true (List.mem_filter.mp hit).2

theorem cover (x y : Late) (before : p ≤ i) :
    ∃ q ∈ points i x y, q ≤ p ∧ x.resolve q = x.resolve p ∧ y.resolve q = y.resolve p := by
  obtain ⟨hx,lx⟩ := valid x p
  obtain ⟨hy,ly⟩ := valid y p
  let q := max (lower p x) (lower p y)
  have sub : q ≤ p := Nat.max_le.mpr ⟨hx,hy⟩
  refine ⟨q,?_,sub,invariant _ (Nat.le_max_left _ _) sub,invariant _ (Nat.le_max_right _ _) sub⟩
  refine List.mem_filter.mpr ⟨?_,decide_eq_true (Nat.le_trans sub before)⟩
  rw [List.mem_cons,List.mem_append]
  unfold q
  rcases Nat.le_total (lower p x) (lower p y) with h|h
  · rw [Nat.max_eq_right h]
    exact ly.imp_right Or.inr
  · rw [Nat.max_eq_left h]
    exact lx.imp_right Or.inl

theorem cancel (a : x.state.resolve q = x.state.resolve p)
    (b : y.state.resolve q = y.state.resolve p) :
    (eval x q).le (eval y q) ↔ (eval x p).le (eval y p) := by
  simp only [eval,Label.le,a,b]
  omega

def compareAt (x y : Ledger) (p : Nat) := decide ((eval x p).le (eval y p))

def check (i : Nat) (x y : Ledger) :=
  (x.state.done == y.state.done) && (points i x.state y.state).all (compareAt x y)

theorem correct : check i x y ↔ Cheaper i x y := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    compareAt,decide_eq_true_eq,Cheaper]
  refine and_congr_right fun _ => ⟨fun h p earlier => ?_,fun h _ hit => h _ (within hit)⟩
  obtain ⟨q,hit,_,a,b⟩ := cover x.state y.state earlier
  exact (cancel a b).mp (h _ hit)

def index : Test := ⟨check,fun _ _ _ => correct⟩

end RCompress.Zstd.Joined.Pending.Bands

namespace RCompress.Zstd.Joined.Pending

theorem Test.unique (f g : Test) : f = g := by
  have e : f.compute = g.compute := by
    funext i x y
    exact Bool.eq_iff_iff.mpr ((f.correct i x y).trans (g.correct i x y).symm)
  cases f;cases g
  cases e
  rfl

theorem identical (f g : Test) (r : Request) : solve r f = solve r g :=
  congrArg (solve r) (Test.unique f g)

end RCompress.Zstd.Joined.Pending
