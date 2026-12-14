import RCompress.Algorithms.HeaderLazy
import RCompress.Cost.AliasPremium

namespace RCompress.Deflate.Variant.Dual
open LZ Wire RCompress.Deflate.Dynamic

def rates (ts : List Token) : Race.Price :=
  ⟨3+oldPrice ts,3+price ts false,3+price ts true⟩

def header (ts : List Token) (f : Bool) := code (Learn.book f ts)

def task (ts : List Token) (a b : Nat) :=
  Race.run (rates ts) a b (fun _ => header ts false) (fun _ => header ts true)

def produce (ts : List Token) (r : Race.Result Bool) :=
  let payload := match r.path with
    | .strict => body (Training.train ts).ll (Training.train ts).dd ts
    | .normal => shortest (Training.train ts) ts
    | .merged => shortest (Learn.book true ts) ts
  pack (close r.header payload)

def costs (ts : List Token) :=
  Race.select (rates ts) (header ts false).length (header ts true).length

variable {ts : List Token} {a b : Nat}

theorem terms (valid : Ready fixedLL fixedD ts) :
    (rates ts).strict+(header ts false).length = (original ts).length ∧
    (rates ts).normal+(header ts false).length = (trial ts false).length ∧
    (rates ts).merged+(header ts true).length = (trial ts true).length := by
  rw [regular,← estimate_eq valid,← estimate_eq valid]
  simp only [rates,header,estimate,Learn.book,Learn.identity]
  omega

private theorem policy_case (x y z : Nat) :
    (if z < y ∧ Race.octets z < Race.octets x then Race.Path.merged
      else if Race.octets y < Race.octets x then .normal else .strict) =
    (if Race.octets (min y z) < Race.octets x then
      if z < y then .merged else .normal
    else .strict) := by
  unfold Race.octets
  repeat' first | rfl | split | omega

theorem min_eq (ts : List Token) :
    (winner ts).length = min (trial ts false).length (trial ts true).length := by
  have a := lower ts true
  have b := lower ts false
  unfold winner at *
  cases h : choice ts <;> rw [h] at a b <;> omega

theorem eval (valid : Ready fixedLL fixedD ts) :
    costs ts = if switch ts then
      (if choice ts then Race.Path.merged else .normal) else .strict := by
  have eq := terms valid
  simp only [costs,Race.select,Race.wins,Race.ordinary,eq.1,eq.2.1,eq.2.2,
    switch,strict,bytes,choice,decide_eq_true_eq,pack_length,min_eq]
  exact policy_case ..

theorem retained (ts : List Token) (a b : Nat) :
    let r := Race.reference (rates ts) a b (header ts false) (header ts true)
    r.header = if r.path = .merged then header ts true else header ts false := by
  simp only [Race.reference,Race.output]

theorem floor (ts : List Token) (f : Bool) : 83 ≤ (header ts f).length :=
  (fee ts f).complete_minimum.1

end RCompress.Deflate.Variant.Dual
