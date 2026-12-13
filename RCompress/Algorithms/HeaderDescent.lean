import RCompress.Algorithms.HeaderRefit
import RCompress.Formats.Deflate.JointHeader

namespace RCompress.Deflate.Describe.Refit
open RCompress.Deflate.Dynamic Joint

def Valid (b : Books) (z : Proposal) := ∃ ds, prepare .complete b ds = some z

variable {b : Books} {x y : Proposal} {i n : Nat}

theorem structure_of (ok : Valid b x) :
    Shape x.info.fields ∧ Plan (Raw x.info.fields) none (input b) x.route.commands ∧
      x.route.price = cost (Raw x.info.fields) x.route.commands := by
  obtain ⟨ds,hit⟩ := ok
  obtain ⟨m,_,next⟩ := Option.bind_eq_some_iff.mp hit
  split at next
  next usable =>
    obtain ⟨q,got,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    rw [quote_eq] at got
    exact ⟨from_meta usable.1,(Describe.optimal _ _).sound _ got⟩
  next => contradiction

theorem retune (count : CountsOK b) (legal : Legal .complete b.literals b.distances)
    (ok : Valid b x) :
    ∃ y, prepare .complete b (fit x.route.commands) = some y ∧ y.length ≤ x.length := by
  obtain ⟨old,path,bill⟩ := structure_of ok
  obtain ⟨shape,size,support,bound⟩ := minimal old (support_of_plan path)
  have possible := plan_of_support path support
  obtain ⟨m,plan,valid,fields⟩ := to_meta count shape
  have can : Plan (prices m) none (input b) x.route.commands := by
    rw [prices,fields];exact possible
  obtain ⟨y,hit,price⟩ := (Describe.optimal _ _).cover _ can
  refine ⟨⟨m,y⟩,?_,?_⟩
  · simp only [prepare,plan,Option.bind_eq_bind,Option.bind_some,valid,legal,and_self,
      ↓reduceIte,quote_eq]
    change (solve (prices m) (input b)).bind _ = _
    rw [hit];rfl
  · change y.price ≤ cost (Raw m.fields) _ at price
    rw [fields] at price
    simp only [Proposal.length,fields]
    omega

def step (b : Books) (z : Proposal) :=
  (prepare .complete b (fit z.route.commands)).getD z

def iterate (b : Books) (z : Proposal) : Nat → Proposal
  | 0 => z
  | n+1 =>
    let y := step b z
    if y.length < z.length then iterate b y n else z

theorem next_ok (count : CountsOK b) (legal : Legal .complete b.literals b.distances)
    (ok : Valid b x) : Valid b (step b x) ∧ (step b x).length ≤ x.length := by
  obtain ⟨y,hit,le⟩ := retune count legal ok
  rw [step,hit,Option.getD_some]
  exact ⟨⟨_,hit⟩,le⟩

theorem improves (count : CountsOK b) (legal : Legal .complete b.literals b.distances)
    (ok : Valid b x) (n : Nat) :
    Valid b (iterate b x n) ∧ (iterate b x n).length ≤ x.length ∧
    (x.length ≤ n → (step b (iterate b x n)).length = (iterate b x n).length) := by
  induction n generalizing x with
  | zero =>
    rw [iterate]
    exact ⟨ok,Nat.le_refl _,fun le => Nat.le_antisymm (next_ok count legal ok).2
      (Nat.le_trans le (Nat.zero_le _))⟩
  | succ n ih =>
    rw [iterate]
    obtain ⟨valid,le⟩ := next_ok count legal ok
    split
    next better =>
      obtain ⟨final,bound,finish⟩ := ih valid
      exact ⟨final,Nat.le_trans bound le,fun enough => finish (by omega)⟩
    next no => exact ⟨ok,Nat.le_refl _,fun _ => Nat.le_antisymm le (Nat.le_of_not_gt no)⟩

theorem extra (b : Books) (x : Proposal) (i n : Nat) :
    (iterate b x (i+n)).length ≤ (iterate b x i).length := by
  have cheaper (z : Proposal) (k : Nat) : (iterate b z k).length ≤ z.length := by
    induction k generalizing z with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      rw [iterate];split
      next le => exact Nat.le_trans (ih _) (Nat.le_of_lt le)
      next => exact Nat.le_refl _
  induction i generalizing x with
  | zero => rw [Nat.zero_add,iterate];exact cheaper _ _
  | succ i ih =>
    rw [Nat.succ_add,iterate]
    conv => rhs;rw [iterate]
    split
    · exact ih _
    · exact Nat.le_refl _

end RCompress.Deflate.Describe.Refit
