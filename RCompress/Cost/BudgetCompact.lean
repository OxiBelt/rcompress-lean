import RCompress.Formats.Brotli.BudgetLeast

namespace RCompress.Brotli.Retention
open Resize

/-- No possible cut exceeds the original dictionary. A singleton
    above that limit acts like an unsaturated equality test. -/
def Words.compact (d : Nat) : Words → Words
  | .absent => .absent
  | .one n => if n ≤ d then .one n else .varied d
  | .varied n => .varied (min d n)

def Words.code : Words → Nat
  | .absent => 0
  | .one n => 2*n+1
  | .varied n => 2*n+2

def Words.unpack : Nat → Words
  | 0 => .absent
  | k+1 => if k%2 = 0 then .one (k/2) else .varied (k/2)

theorem Words.decode (x : Words) : unpack x.code = x := by
  cases x with
  | absent => rfl
  | one n | varied n =>
    rw [code]
    simp only [unpack] <;>
      split <;> first | omega | congr 1;omega

theorem Words.capacity (x : Words) (d : Nat) :
    (x.compact d).code < 2*d+3 := by
  cases x <;> simp only [compact]
  all_goals try split
  all_goals simp only [code] <;> omega

theorem Words.retain (x : Words) (d g c : Nat) (small : c ≤ d) :
    (x.compact d).Fits g c ↔ x.Fits g c := by
  cases x <;> simp only [compact]
  all_goals try split
  all_goals simp only [Fits] <;> omega

def Budget.compact (d : Nat) (p : Budget) := {p with words := p.words.compact d}

def summary (a d : Nat) : List Site → Budget
  | [] => {}
  | x::xs => ((observe a d x).compact d |>.join (summary a d xs)).compact d

variable {a d b k : Nat} {p : Budget} {ss : List Site}

theorem retain (p : Budget) (a d b k : Nat) :
    (p.compact d).Fits a d b k ↔ p.Fits a d b k := by
  simp only [Budget.compact,Budget.Fits,Words.retain _ _ _ _ (Nat.sub_le ..)]

theorem summarize (ss : List Site) (a d b k : Nat) :
    (summary a d ss).Fits a d b k ↔ (collect a d ss).Fits a d b k := by
  induction ss with
  | nil => rfl
  | cons x xs ih => rw [summary,collect,retain,joined,joined,retain,ih]

theorem sameLeast (ss : List Site) (a d b : Nat) :
    (summary a d ss).least a d b = (collect a d ss).least a d b := by
  apply Option.ext
  intro k
  simp only [least_iff,summarize]

theorem compact_bounds (a d : Nat) (ss : List Site) :
    (summary a d ss).window ≤ a ∧
    (summary a d ss).retained ≤ d ∧
    (summary a d ss).words.code < 2*d+3 := by
  have ok := (summarize ss a d a d).mpr (original a d ss)
  refine ⟨ok.1,ok.2.1,?_⟩
  cases ss with
  | nil => simp [summary,Words.code]
  | cons x xs => exact Words.capacity _ d

theorem fields {a d : Nat} (window : a ≤ 2^62-16) (dictionary : d ≤ 2^62-16)
    (ss : List Site) :
    (summary a d ss).window < 2^62 ∧ (summary a d ss).retained < 2^62 ∧
      (summary a d ss).words.code < 2^63 := by
  have := compact_bounds a d ss;omega

end RCompress.Brotli.Retention
