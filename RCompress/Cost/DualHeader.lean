import RCompress.Cost.DualRegular
import RCompress.Algorithms.PriceGate

namespace RCompress.Brotli.Run.Dual
open Wire PrefixCode

variable {o : Aux.Offer} {ws : List Nat} {n s : Nat} {c : Code} {xs : Bits}

theorem singleton_flat (ok : Aux.Input n ws)
    (one : Aux.Quoted (pieces 8 ws) o (.single s)) :
    FlatCost.detect ws ≠ none := by
  obtain ⟨ops,t,on,run,_⟩ := Aux.source ok one
  obtain ⟨low,hi,rfl⟩ := Collapse.count run on (Aux.fill_book ok)
  obtain ⟨positive,cap⟩ := Collapse.bounds low hi
  have detected := FlatCost.detected.mpr
    (show 0 < Collapse.value s ∧ Collapse.value s ≤ 15 ∧
       2^Collapse.value s ≤ (Collapse.flat (Collapse.value s)).length ∧
       Collapse.flat (Collapse.value s) =
         Aux.paddedTo (Collapse.flat (Collapse.value s)).length (Collapse.flat (Collapse.value s))
      from ⟨positive,cap,by simp [Collapse.flat],by simp [Aux.paddedTo]⟩)
  rw [detected];simp

theorem header (ok : Aux.Input n ws) (notFlat : FlatCost.detect ws = none)
    (many : 4 < (Tiny.support ws).length)
    (read : (prefixCode n).accepts c xs) (shape : Aux.Has c ws) (p : Nat) :
    predict p ws ≤ xs.length := by
  rcases Aux.either_form ok shape read with ⟨tail,rfl,hit⟩|⟨y,hit,le⟩
  · have part := Tiny.accepts_all ok shape hit
    simp [Tiny.simpleWires,Nat.not_le_of_lt many] at part
  have good := pieces_good 8 ws ok.bound
  apply Nat.le_trans _ le
  rcases List.mem_append.mp hit with single|regular
  · obtain ⟨i,low,found⟩ := List.mem_filterMap.mp single
    obtain ⟨k,fee,eq⟩ := Option.bind_eq_some_iff.mp found
    cases eq
    obtain ⟨built,read⟩ := Aux.one_read (List.mem_range.mp low)
    have quoted : Aux.Quoted (pieces 8 ws)
        ⟨Aux.bypass i,Aux.oneFields i,2+2*(18-Aux.bypass i)+k⟩ (.single i) :=
      ⟨Aux.bypass_ok _,built,read,Aux.one_known i,k,fee,by
        dsimp only;rw [(Aux.one_live (List.mem_range.mp low)).2.2]⟩
    exact False.elim (singleton_flat ok quoted notFlat)
  · obtain ⟨all,closed⟩ := Aux.possible good regular
    obtain ⟨aux,quote⟩ := Aux.regular_quoted all closed
    cases aux with
    | single i => exact False.elim (singleton_flat ok quote notFlat)
    | regular a => exact against_regular ok all quote _

def bound (p n : Nat) (ws : List Nat) :=
  let trimmed := Aux.trim ws
  let base := Write.Train.floor n
  if (Tiny.support trimmed).length ≤ 4 ∨ FlatCost.detect trimmed ≠ none then base
  else max base (predict p trimmed)

theorem sound (fit : Fits ws 15) (full : used ws 15 = 32768) (size : ws.length ≤ n)
    (read : (prefixCode n).accepts c xs) (shape : Aux.Has c ws) (p : Nat) :
    bound p n ws ≤ xs.length := by
  have low : Write.Train.floor n ≤ xs.length := (Write.Train.facts read).1
  have okay := Aux.trimmed fit full
  have ready : Aux.Input n (Aux.trim ws) := {okay with size := Nat.le_trans okay.size size}
  have h : Aux.Has c (Aux.trim ws) := by
    rw [← Aux.Has.pad (n := ws.length),(Aux.trim_ok ws).2.2];exact shape
  simp only [bound]
  split
  · exact low
  next high =>
    have normal : FlatCost.detect (Aux.trim ws) = none := Classical.byContradiction
      (fun ne => high (.inr ne))
    have large : 4 < (Tiny.support (Aux.trim ws)).length := Nat.lt_of_not_ge (fun le => high (.inl le))
    have := header ready normal large read h p
    omega

end RCompress.Brotli.Run.Dual
