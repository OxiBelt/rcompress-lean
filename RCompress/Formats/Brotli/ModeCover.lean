import RCompress.Formats.Brotli.ModeMenu
import RCompress.Formats.Brotli.ResizeCover

namespace RCompress.Brotli.Bridge.Menu
open Wire Resize

/-- This comparison uses only wire size and declared window. -/
def objective (z : Key) (w : Window) : Cost := ⟨8*z.bytes w,0,w.size⟩
def cost (p : Image) (w : Window) : Cost := ⟨8*(serialize w p.rows).length,0,w.size⟩

variable {p : Image} {target shared : Bool} {w v : Window}
  {t : ContextTables} {d : Sources} {file : Bytes} {k : Nat}

theorem objective_eq (yes : p.Allows target w) : objective (key p) w = cost p w := by
  rw [objective,prices p yes.1];rfl

theorem no_more (ok : p.Valid t d shared k file)
    (left : p.Allows target v) (right : p.Allows target w)
    (low : v.bits ≤ w.bits)
    (short : v.wire.length ≤ w.wire.length) :
    (cost p v).NoWorse (cost p w) := by
  refine ⟨Nat.mul_le_mul_left _ ?_,Nat.le_refl _,(order left.1 right.1).mpr low⟩
  by_cases same : v.large = w.large
  · rw [← exact_quote,← exact_quote,quoteBytes,quoteBytes,same]
    unfold PhaseMap.octets;omega
  have a : v.large = false := by
    cases x : v.large with
    | false => rfl
    | true =>
      have y : w.large = false := by cases y : w.large <;> simp_all
      have small := ordinary_width right.1 y
      have big := large_width x
      omega
  have b : w.large = true := by cases y : w.large <;> simp_all
  obtain ⟨_,_,_,run,_⟩ := ok
  exact (run.envelope left.1 a b).1

def candidates (p : Image) (target : Bool) : List Window :=
  let xs := if level p < (other p).bits then [first p,other p] else [first p]
  xs.filter fun w => decide (p.Allows target w)

theorem mem_candidates :
    w ∈ candidates p target ↔
      (w = first p ∨ w = other p) ∧ p.Allows target w ∧
        (w = first p ∨ level p < w.bits) := by
  unfold candidates
  dsimp only
  rw [List.mem_filter,decide_eq_true_eq]
  split <;> simp only [List.mem_cons,List.not_mem_nil,or_false] <;> grind

theorem coverage (ok : p.Valid t d shared k file) (yes : p.Allows target w) :
    ∃ u ∈ candidates p target, (cost p u).NoWorse (cost p w) := by
  obtain ⟨valid,low⟩ := first_valid ok yes
  have hit : first p ∈ candidates p target :=
    mem_candidates.mpr ⟨.inl rfl,valid,.inl rfl⟩
  by_cases fits : (first p).wire.length ≤ w.wire.length
  · exact ⟨_,hit,no_more ok valid yes low fits⟩
  have short := Nat.lt_of_not_ge fits
  have normal : w.large = false := by
    cases mode : w.large with
    | false => rfl
    | true =>
      have big := large_width mode
      rw [width] at fits
      repeat' first | omega | split at fits
  have high : w.bits ≤ 24 := by simpa [Window.Valid,normal] using yes.1.2
  have strict : level p < w.bits := by
    by_cases eq : level p = w.bits
    · have same : first p = w := by
        unfold first
        rw [eq,decide_eq_false (by omega : ¬24 < w.bits),← normal]
      exact False.elim (fits (Nat.le_of_eq (congrArg (fun a : Window => a.wire.length) same)))
    · omega
  obtain ⟨more,levelOK,widthOK⟩ := other_valid ok yes strict normal short
  have choice : first p = other p ∨ level p < (other p).bits := by
    by_cases eq : level p = (other p).bits
    · exact .inl (Resize.unique eq (by
        simp [first,other,show ¬24 < level p by omega]))
    · exact .inr (by have := (first_valid ok more).2;omega)
  exact ⟨other p,mem_candidates.mpr ⟨.inr rfl,more,choice.imp_left Eq.symm⟩,
    no_more ok more yes levelOK widthOK⟩

end RCompress.Brotli.Bridge.Menu
