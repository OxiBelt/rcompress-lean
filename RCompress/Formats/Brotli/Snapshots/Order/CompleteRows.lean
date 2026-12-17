import RCompress.Formats.Brotli.Snapshots.Order.AlignedMenu
import RCompress.Formats.Brotli.Snapshots.Pages.EndpointSelection
import RCompress.Formats.Brotli.Builtin

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

open Palette

def Dyadic (n : Nat) := n = 0 ∨ ∃ k : Nat, n = 2^k

theorem allDyadic {len : Nat} (n : Dyadic len) : Divides len Page.Ends.units := by
  have powers : ∀ u ∈ Page.Ends.units, ∃ d : Nat, u = 2^d := by
    intro u h
    have hs : ∃ i : Fin 8, u = 2^i.val := by
      have items : ∀ z ∈ Page.Ends.units, ∃ i : Fin 8, z = 2^i.val := by decide +kernel
      exact items _ h
    exact ⟨hs.choose.val,hs.choose_spec⟩
  intro u h
  obtain ⟨d,rfl⟩ := powers _ h
  right
  rcases n with rfl|⟨k,rfl⟩
  · exact .inl (Nat.zero_le _)
  · rw [show 8*2^d = 2^(3+d) by rw [Nat.pow_add]]
    rcases Nat.le_total k (3+d) with a|b
    · exact .inl (Nat.pow_le_pow_right (by decide) a)
    · exact .inr (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ b))

theorem standardSizes (s : Standard) (n : Nat) :
    Dyadic (population s.dict.words.depths n) ∧ population s.dict.words.depths n ≤ 2048 := by
  rw [population]
  split
  · exact ⟨.inl rfl,by decide⟩
  next =>
    refine ⟨.inr ⟨_,rfl⟩,?_⟩
    have le : s.dict.words.depths[n]?.getD 0 ≤ 11 := by
      cases h : s.dict.words.depths[n]? with
      | none => decide
      | some k =>
        have mem := List.mem_of_getElem? h
        simp [Standard.dict,depths] at mem
        simp only [Option.getD_some];omega
    exact Nat.pow_le_pow_right (by decide) le

def standard (base vs : List UInt64) := smallest Page.Ends.units base vs

theorem unrestricted {base vs other : List UInt64}
    (ok : Represents base vs) (fit : base.length ≤ 16)
    (row : Dyadic vs.length) (len : vs.length ≤ 2048)
    (u : Nat) (allowed : Dyadic u) (valid : Represents other vs) :
    (standard base vs).2.bytes ≤ (Page.Ends.table u other vs).bytes := by
  have limit : vs.length < 2^24 := by omega
  rcases allowed with rfl|⟨d,rfl⟩
  · exact global ok fit limit (allDyadic row) List.mem_cons_self valid
  · by_cases low : d < 8
    · have allowed : ∀ k : Fin 8, 2^k.val ∈ Page.Ends.units := by decide +kernel
      exact global ok fit limit (allDyadic row) (List.mem_cons_of_mem _ (allowed ⟨d,low⟩)) valid
    · have high := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ d by omega)
      exact Nat.le_trans (global ok fit limit (allDyadic row) List.mem_cons_self valid)
        (unpaged (by omega))

end Pages

end RCompress.Brotli.Snapshots.OrderDP
