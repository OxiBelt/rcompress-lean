import RCompress.Algorithms.DonorTable

namespace RCompress.Deflate.Variant.Donor
open LZ Wire RCompress.Deflate.Dynamic

variable {b : Books} {x : Choice} {ts : List Token} {bs : Bits}

def score (a : Array Nat) (y : Allowed b) :=
  get a y.val.symbol + get a 285 * allotted b y.val

def rows (a : Array Nat) (fee : Allowed b → Nat) :=
  (candidates b a).map fun y => (y,fee y + score a y)

theorem sortable (base : Base b) (ts : List Token) (fee : Allowed b → Nat) :
    rows (tally ts) fee ≠ [] := by
  simp [rows,inhabited base ts]

def choose (base : Base b) (ts : List Token) (fee : Allowed b → Nat) : Allowed b :=
  let a := tally ts
  ((rows a fee).minOn Prod.snd (sortable base ts fee)).1

theorem lift_score (ts : List Token) (y : Allowed b) :
    score (tally ts) y = price b ts y.val := by
  rw [score,get_eq ts (Nat.lt_succ_of_lt y.property.1),get_eq ts (by decide : 285 < 286)]
  rfl

theorem selected (base : Base b) (ts : List Token) (fee : Allowed b → Nat) :
    permits ts (choose base ts fee).val ∧
    ∀ x : Allowed b, permits ts x.val →
      fee (choose base ts fee) + price b ts (choose base ts fee).val ≤
        fee x + price b ts x.val := by
  let winner := (rows (tally ts) fee).minOn Prod.snd (sortable base ts fee)
  have first : winner ∈ rows (tally ts) fee := List.minOn_mem ..
  obtain ⟨z,valid,eq⟩ := List.mem_map.mp first
  have hit : choose base ts fee = z := (congrArg Prod.fst eq).symm
  rw [hit]
  refine ⟨(represented z.property).mp valid,?_⟩
  intro y keep
  have mem : (y,fee y + score (tally ts) y) ∈ rows (tally ts) fee :=
    List.mem_map.mpr ⟨_,(represented y.property).mpr keep,rfl⟩
  have best : winner.2 ≤ fee y + score (tally ts) y := List.apply_minOn_le_of_mem mem
  rw [← eq] at best
  simpa only [lift_score] using best

def leanest (base : Base b) (ts : List Token) := choose base ts (fun _ => 0)

theorem leanest_best (base : Base b) (input : Events b.ll b.dd ts bs) (ok : Can b x)
    (accept : permits ts x) :
    let best := leanest base ts
    permits ts best.val ∧
      (body (revise base best.property).ll (revise base best.property).dd ts).length ≤
      (body (revise base ok).ll (revise base ok).dd ts).length := by
  obtain ⟨yes,cheap⟩ := selected base ts (fun _ => 0)
  refine ⟨yes,?_⟩
  rw [predicted base (leanest base ts).property input yes,predicted base ok input accept]
  exact Nat.add_le_add_left (by simpa [leanest] using cheap ⟨x,ok⟩ accept) _

end RCompress.Deflate.Variant.Donor
