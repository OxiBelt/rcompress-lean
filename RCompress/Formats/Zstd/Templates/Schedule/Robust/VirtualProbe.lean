import RCompress.Formats.Zstd.Templates.Schedule.Robust.DualLedger

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

/-- The virtual job never touches the input. It seeds at most one
    private slot with its credit and has zero reuse fee. -/
def seed (s : State) : Job := ⟨credit s,0,s.toList⟩

theorem singleton (a : Origin) : origins (spike a) = [a] := by
  have ok := (extremes a a).mpr rfl
  have low := ((extremes a _).mp (Reduction.below ok).2).symm
  have lower := (interval a _).mp ok
  have up := (Schedule.high (spike a) _).mp (Nat.le_refl _)
  have highByte := up.2 (UInt8.ofNat a.val) (by simp [spike])
  have eq : (UInt8.ofNat a.val).toNat = a.val :=
    UInt8.toNat_ofNat_of_lt (show a.val < 256 by omega)
  rw [eq] at highByte
  have wid : span (spike a) = 1 := by unfold span;rw [low];omega
  rw [origins,wid,low]
  change [asOrigin a.val] = [a]
  exact congrArg (fun b => [b]) (Fin.ext (Nat.mod_eq_of_lt a.isLt))

theorem seedEffect (s : State) :
    active (seed s) = s.toList ∧ active (gate s) = s.toList ∧
    extra (gate s) = extra (seed s) := by
  cases s with
  | none =>
    have r : (gate none).reuse = 8 := by decide
    simp [active,seed,credit,emptyPrice,r,extra]
  | some a =>
    have pos : 0 < credit (some a) := Nat.lt_of_lt_of_le (by decide : 0 < 5)
      (Reduction.runs (Reduction.group a)).2.1
    have xs : (gate (some a)).allowed = [a] := singleton a
    obtain ⟨p,r,_⟩ := fees a
    simp [active,seed,p,r,xs,pos,extra]

theorem sameEdits (l : Ledger) (s : State) : advance l (seed s) = advance l (gate s) := by
  obtain ⟨a,b,c⟩ := seedEffect s
  simp only [advance,changes,extend,b,c,a]

def run (s : State) (js : List Job) := js.foldl advance (advance {} (seed s))

theorem run_eq (s : State) (js : List Job) : run s js = scan s js := by
  rw [run,sameEdits,scan]

end Robust

end RCompress.Zstd.Templates.Schedule
