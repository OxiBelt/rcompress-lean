import RCompress.Formats.Zstd.Joint.BitClasses

namespace RCompress.Zstd.Joined.Pending
open LZ LZ.Wave.Joint RCompress.Zstd.Quotient

abbrev Ledger := Encoding Late Unit

/-- The label if exactly p earlier literal bytes are absorbed. -/
def eval (x : Ledger) (p : Nat) : Label :=
  let z := x.state.resolve p
  ⟨z.1,x.bits+8*p+(if x.state.done then 0 else 17)+z.2⟩

variable {x y z : Ledger} {ts : List Token} {i : Nat}

theorem exact (ok : machine.tariff.Encodes ts x) (p : Nat) :
    eval x p = BitPath.key p ts := by
  obtain rfl := machine.unique.mp ok
  obtain ⟨state,amount⟩ := representation ts
  simp only [eval,BitPath.key,Joined.exact,finish,state,amount,tag,beq_iff_eq]
  congr 1;omega

theorem used (ok : machine.tariff.Encodes ts x) (p : Nat) :
    BitPath.Used p ts ↔ x.state.done = false := by
  obtain rfl := machine.unique.mp ok
  rw [(representation ts).1,tag,BitPath.Used,Ne,← List.length_eq_zero_iff,count_eq]
  simp

theorem base (x : Ledger) : (eval x 0).bits = x.bits + endCharge x.state := by
  simp [eval,endCharge,Nat.add_assoc]

def Cheaper (i : Nat) (x y : Ledger) :=
  x.state.done = y.state.done ∧ ∀ p, p ≤ i → (eval x p).le (eval y p)

theorem Cheaper.refl (x : Ledger) (i : Nat) : Cheaper i x x :=
  ⟨rfl,fun _ _ => .refl _⟩

theorem Cheaper.trans (left : Cheaper i x y) (right : Cheaper i y z) : Cheaper i x z :=
  ⟨left.1.trans right.1,fun _ h => (left.2 _ h).trans (right.2 _ h)⟩

theorem Cheaper.initial (low : Cheaper i x y) :
    x.bits + endCharge x.state ≤ y.bits + endCharge y.state := by
  have h := low.2 0 (Nat.zero_le _)
  rw [Label.le,base,base] at h;omega

def test (i : Nat) (x y : Ledger) :=
  (x.state.done == y.state.done) &&
    (List.range (i+1)).all (fun p => decide ((eval x p).le (eval y p)))

theorem test_iff : test i x y ↔ Cheaper i x y := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    Nat.lt_succ_iff,decide_eq_true_eq,Cheaper]

end RCompress.Zstd.Joined.Pending

namespace RCompress.Zstd.Joined.Pending
open LZ RCompress.Zstd.Quotient

variable {x y : Ledger} {ts us : List Token} {i j : Nat}

theorem shrink (ok : Cheaper i x y) (le : j ≤ i) : Cheaper j x y :=
  ⟨ok.1,fun _ low => ok.2 _ (Nat.le_trans low le)⟩

theorem original (same : x.state = y.state) (low : x.bits ≤ y.bits) (i : Nat) :
    Cheaper i x y := by
  refine ⟨congrArg Late.done same,?_⟩
  intro p _
  simp only [Label.le,eval,same,gap,FSE.penalty,Nat.lt_irrefl,ite_false]
  omega

theorem key (a : machine.tariff.Encodes ts x) (b : machine.tariff.Encodes us y) :
    Cheaper i x y ↔
      (BitPath.Used 0 ts ↔ BitPath.Used 0 us) ∧
      ∀ p, p ≤ i → (BitPath.key p ts).le (BitPath.key p us) := by
  simp only [Cheaper,used a,used b,exact a,exact b]
  cases x.state.done <;> cases y.state.done <;> simp

end RCompress.Zstd.Joined.Pending
