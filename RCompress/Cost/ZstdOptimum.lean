import RCompress.Cost.ZstdPrice
import RCompress.Formats.Zstd.Group

/-! Sharpness for local prices. The inequalities range over all legal
    successor triples, without a distribution over those triples. -/
namespace RCompress.Zstd.Estimate
open RCompress.Zstd.Seq LZ Bellman

def observed (q : Sequence) (y : States) : Option Nat :=
  (previous defaults (codes q) y).map fun (_,bs) => rowBits q bs.length

def rowPrice (p : Price) (a : Bytes) (d n : Nat) :=
  sum p (a.map Token.lit) + p (.copy d n)

/-- A local certificate covers any literal residue and each non-final
    explicit match from every possible successor state. The lower and
    upper factors use the same integer-denominated price. -/
def LocalCertificate (p : Price) (lo hi : Nat) :=
  0 < lo ∧ (∀ b, lo*8 ≤ p (.lit b) ∧ p (.lit b) ≤ hi*8) ∧
  ∀ (a : Bytes) (d n : Nat) (y : States) (bits : Nat),
    a.length + n ≤ 131072 → 0 < d → Range Group.limits d n → y.Below defaults →
    observed ⟨a.length,d+3,n⟩ y = some bits →
    lo*bits ≤ rowPrice p a d n ∧ rowPrice p a d n ≤ hi*bits

theorem row_price (a : Bytes) (d n : Nat) :
    rowPrice price a d n = fee ⟨a.length,d+3,n⟩ := by
  have flat : sum price (a.map Token.lit) = 200*a.length := by
    induction a with
    | nil => rfl
    | cons b a ih =>
      rw [List.map_cons,sum_cons,ih,List.length_cons]
      change 200 + _ = _
      omega
  simp only [rowPrice,flat,price,fee,offsetFee,Nat.add_assoc]

theorem certified : LocalCertificate price 23 25 := by
  refine ⟨by decide,fun _ => by change 23*8 ≤ 200 ∧ 200 ≤ 25*8;decide,?_⟩
  intro a d n y bits fits pos interval _ wire
  obtain ⟨⟨x,bs⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp wire
  have minimum : 3 ≤ n := interval.2.2.1
  have ok := local_bound (q := ⟨a.length,d+3,n⟩)
    (show a.length ≤ 131071 by omega) (show 4 ≤ d+3 by omega) hit
  rw [row_price]
  exact ⟨ok.1,ok.2.1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem extremes :
    observed ⟨0,4,5⟩ zero = some 15 ∧
    observed ⟨1,4,5⟩ ⟨32,0,32⟩ = some 25 := by decide +kernel

theorem necessary {p : Price} {lo hi : Nat} (test : LocalCertificate p lo hi) :
    25*lo ≤ 23*hi := by
  have low := (test.2.2 [] 1 5 zero 15 (by decide) (by decide) (by decide) (by unfold Triple.Below;decide +kernel)
    extremes.1).2
  have high := (test.2.2 [0] 1 5 ⟨32,0,32⟩ 25 (by decide) (by decide) (by decide) (by unfold Triple.Below;decide +kernel)
    extremes.2).1
  have literal := (test.2.1 0).2
  change 0 + p (.copy 1 5) ≤ hi*15 at low
  change lo*25 ≤ p (.lit 0) + 0 + p (.copy 1 5) at high
  omega

/-- The certified ratio is best in the local additive class. -/
theorem sharp : LocalCertificate price 23 25 ∧
    ∀ p a b, LocalCertificate p a b → 25*a ≤ 23*b :=
  ⟨certified,fun _ _ _ h => necessary h⟩

/-- Even a state-blind price arbitrary in the whole triple of
    lengths and offset, with no additive separation, cannot improve
    the local ratio. The same request exercises both extremes. -/
def WholeRows (p : Sequence → Nat) (lo hi : Nat) :=
  0 < lo ∧ ∀ (q : Sequence) (y : States) (bits : Nat), sized q →
    q.literals+q.length ≤ 131072 → 4 ≤ q.offset → q.offset ≤ 131074 →
    y.Below defaults → observed q y = some bits →
    lo*bits ≤ p q ∧ p q ≤ hi*bits

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem same_row : observed ⟨1,4,5⟩ zero = some 23 := by decide +kernel

theorem whole_sharp : WholeRows fee 23 25 ∧
    ∀ p a b, WholeRows p a b → 25*a ≤ 23*b := by
  constructor
  · refine ⟨by decide,?_⟩
    intro q y bits fit _ explicit _ _ wire
    obtain ⟨⟨x,bs⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp wire
    have b := local_bound fit.1 explicit hit
    exact ⟨b.1,b.2.1⟩
  · intro p a b h
    have one := h.2 ⟨1,4,5⟩ zero 23 (by decide) (by decide) (by decide) (by decide)
      (by unfold Triple.Below;decide +kernel) same_row
    have two := h.2 ⟨1,4,5⟩ ⟨32,0,32⟩ 25 (by decide) (by decide) (by decide) (by decide)
      (by unfold Triple.Below;decide +kernel) extremes.2
    omega

end RCompress.Zstd.Estimate
