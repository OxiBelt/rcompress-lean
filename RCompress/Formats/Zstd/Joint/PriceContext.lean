import RCompress.Formats.Zstd.Joint.ResidualFilter

namespace RCompress.Zstd.Joined.Stored.Compact.Box
open LZ LZ.Wave LZ.Wave.Joint RCompress.Zstd.Quotient

abbrev Ledger := Encoding Position Unit

/-- A normalized payment, evaluated from an index representative.
    This is total even for input codes outside the reachable set. -/
def delta (k : Kind) (a : Option Nat) (p : Nat) :=
  let n := k.witness a
  k.meter.pay (n+p) - k.meter.pay n

theorem actual (k : Kind) (h n p : Nat) (le : p ≤ h) :
    delta k (k.code h n) p = k.meter.pay (n+p) - k.meter.pay n := by
  rw [delta,k.reconstruct _ le,k.recover (k.contains h n),k.reconstruct _ le]

def due (u : Bool) (s : Key) (l c : Nat) :=
  delta (litKind u) s.lit l + delta .sequences s.seq c

def eval (u : Bool) (x : Ledger) (l c p : Nat) : Label :=
  let a := x.state.late.resolve p
  ⟨a.1,x.bits + due u x.state.key l c + a.2⟩

def Lower (u : Bool) (i : Nat) (x y : Ledger) :=
  x.state.late.done = y.state.late.done ∧
    ∀ l ≤ i, ∀ c ≤ i/3, ∀ p ≤ i, (eval u x l c p).le (eval u y l c p)

variable {x y z : Ledger} {u : Bool} {i : Nat}

theorem Lower.refl (x : Ledger) (u : Bool) (i : Nat) : Lower u i x x :=
  ⟨rfl,fun _ _ _ _ _ _ => .refl _⟩

theorem Lower.trans (a : Lower u i x y) (b : Lower u i y z) : Lower u i x z :=
  ⟨a.1.trans b.1,fun _ hl _ hc _ hp => (a.2 _ hl _ hc _ hp).trans (b.2 _ hl _ hc _ hp)⟩

theorem same (eq : x.state = y.state) (low : x.bits ≤ y.bits) (u : Bool) (i : Nat) :
    Lower u i x y := by
  refine ⟨congrArg (fun s : Position => s.late.done) eq,?_⟩
  intro l _ c _ p _
  simp only [eval,eq,Label.le,gap,FSE.penalty,Nat.lt_irrefl,ite_false];omega

theorem final (ok : Lower u i x y) :
    x.bits + (16+(x.state.late.resolve 0).2) ≤ y.bits + (16+(y.state.late.resolve 0).2) := by
  have low := ok.2 _ (Nat.zero_le _) _ (Nat.zero_le _) _ (Nat.zero_le _)
  simp only [eval,Label.le,due,delta,Nat.add_zero,Nat.sub_self] at low
  omega

def brute (u : Bool) (i : Nat) (x y : Ledger) :=
  x.state.late.done == y.state.late.done &&
  (List.range (i+1)).all fun l =>
    (List.range (i/3+1)).all fun c =>
      (List.range (i+1)).all fun p =>
        decide ((eval u x l c p).le (eval u y l c p))

theorem exact : brute u i x y ↔ Lower u i x y := by
  simp only [brute,Lower,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    Nat.lt_succ_iff,decide_eq_true_eq]

end RCompress.Zstd.Joined.Stored.Compact.Box
