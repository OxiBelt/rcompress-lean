import RCompress.Algorithms.OpenStep

namespace RCompress.Deflate.Allocate
open Collect Splice

def costs (ts : List Ticket) := ts.map Ticket.saved
def mandatory (ts : List Ticket) := (ts.map Ticket.debit).sum
def baseline (ts : List Ticket) := (ts.map Ticket.start).sum

def offers (cap : Nat) (fs : List Entry) := fs.map (ticket cap)

variable {cap n : Nat} {fs : List Entry} {bs : Bytes}

theorem inputPrices (ok : Inputs fs) (c : 0 < cap) :
    Marginal.Domain (costs (offers cap fs)) := by
  intro g mem
  obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨f,seen,rfl⟩ := List.mem_map.mp hit
  exact domain c (ok f seen)

theorem Open.competitor (c : 0 < cap) (ok : Inputs fs) (plan : Open cap fs bs n) :
    let ts := offers cap fs
    ∃ ys : List Nat, ys.Sublist (costs ts) ∧ mandatory ts + ys.length ≤ n ∧
      baseline ts ≤ bs.length+ys.sum := by
  induction plan with
  | done => exact ⟨[],.slnil,Nat.le_refl _,Nat.le_refl _⟩
  | @step f fs pad out used legal tail ih =>
    obtain ⟨one,more⟩ := List.forall_mem_cons.mp ok
    obtain ⟨b,space,wire⟩ := bound c one legal
    obtain ⟨ys,valid,count,price⟩ := ih more
    unfold EditBudget.amount at wire
    cases b with
    | false =>
      refine ⟨ys,List.Sublist.cons _ valid,?_⟩
      simp only [offers,mandatory,baseline,List.map_cons,List.sum_cons,
        List.length_append,Bool.toNat_false,Bool.false_eq_true,↓reduceIte] at *
      omega
    | true =>
      refine ⟨_,List.Sublist.cons_cons (ticket cap f).saved valid,?_⟩
      simp only [offers,mandatory,baseline,List.map_cons,List.sum_cons,
        List.length_append,List.length_cons,Bool.toNat_true,↓reduceIte] at *
      omega

theorem Open.required (c : 0 < cap) (ok : Inputs fs) (plan : Open cap fs bs n) :
    mandatory (offers cap fs) ≤ n := by
  obtain ⟨_,_,le,_⟩ := plan.competitor c ok
  omega

theorem Open.lower (c : 0 < cap) (ok : Inputs fs) (plan : Open cap fs bs n)
    {extra : Nat} (le : n ≤ mandatory (offers cap fs)+extra) :
    baseline (offers cap fs) ≤ bs.length + Marginal.optimum (costs (offers cap fs)) extra := by
  obtain ⟨ys,sub,size,price⟩ := plan.competitor c ok
  have opt : ys.sum ≤ Marginal.optimum (costs (offers cap fs)) extra :=
    (Marginal.optimal (inputPrices ok c) _).2.2.2 _ ⟨ys,sub,by omega,rfl⟩
  omega

end RCompress.Deflate.Allocate
