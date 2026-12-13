import RCompress.Cost.ChainMinimum

namespace RCompress.Brotli.Run.Extreme
open Wire Aux Limit.Peak

def z := [0,0,0,0]
def p := [0,0,0,0,0]
def rest := [2,4,6]
def widths := [9] ++ (List.replicate 587 0 ++ (List.replicate 343 9 ++ rest))
def ops := [Op.mk 9 0] ++ (chain 0 z ++ (chain 9 p ++ plain rest))

theorem size : widths.length = 934 := by
  simp only [widths,rest,List.length_append,List.length_replicate,List.length_cons,List.length_nil]

theorem good {n : Nat} (room : 934 ≤ n) : Input n widths := by
  have fit : ∀ w ∈ widths, w ≤ 15 := by
    simp only [widths,rest,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil];grind
  refine ⟨by rw [size];exact room,fit,?_,?_⟩
  · rw [← mass_eq fit]
    simp only [widths,List.singleton_append,mass,List.map_cons,List.map_append,List.map_replicate,
      List.sum_cons,List.sum_append,List.sum_replicate_nat]
    rfl
  · simp only [widths,Closed,List.getLast?_append,rest];decide +kernel

theorem zeros : Digits (radix (tag 0)) z 587 := by
  have path : Digits 8 [0,0,0,0] 587 :=
    Digits.more (.more (.more (.first (x := 0) (by decide)) (x := 0) (by decide))
      (x := 0) (by decide)) (x := 0) (by decide)
  exact path

theorem others : Digits (radix (tag 9)) p 343 := by
  have path : Digits 4 [0,0,0,0,0] 343 :=
    Digits.more (.more (.more (.more (.first (x := 0) (by decide)) (x := 0) (by decide))
      (x := 0) (by decide)) (x := 0) (by decide)) (x := 0) (by decide)
  exact path

theorem firstNine : Expands {} [Op.mk 9 0] [9] ⟨9,0,0⟩ := literal _ (by decide)

theorem afterZeros :
    Expands ⟨9,0,0⟩ (chain 0 z) (List.replicate 587 0) ⟨9,17,587⟩ :=
  chain_ok (by decide) (by decide) (by simp) zeros

theorem both : Contains ops 0 4 ∧ Contains ops 9 5 := by
  refine ⟨⟨_,z,_,_,_,_,rfl,firstNine,by decide,by decide,by simp,zeros,by decide⟩,?_⟩
  exact ⟨_,p,plain rest,_,_,_,by rw [ops,List.append_assoc],firstNine.append afterZeros,by decide,
    by decide,fun _ => rfl,others,by decide⟩

theorem program : ∃ t, Expands {} ops widths t := by
  have main := chain_ok (r := ⟨9,17,587⟩) (by decide) (by decide) (fun _ => rfl) others
  obtain ⟨_,_,_,tail⟩ := plain_ok (ws := rest) (by simp [rest]) ⟨9,16,343⟩
  exact ⟨_,firstNine.append (afterZeros.append (main.append tail))⟩

theorem support : Supported tree ops := by
  intro a hit
  have small : a.symbol ≤ 17 := by
    have all : ops.all (fun a => a.symbol ≤ 17) := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all a hit)
  by_cases lt : a.symbol < 16
  · exact ((Limit.Peak.active.2 _ 5).mp (entriesOk.2.2.2.2.2 _ lt)).1
  apply ((Limit.Peak.active.2 _ 2).mp _).1
  rcases (by omega : a.symbol = 16 ∨ a.symbol = 17) with eq|eq <;> rw [eq] <;> decide +kernel

def wire := witness 0 entries tree ops

theorem sharpBoth {n : Nat} (room : 934 ≤ n) :
    (prefixCode n).accepts (book (good room)) wire := by
  obtain ⟨_,run⟩ := program
  exact transmit (o := ⟨0,entries,0⟩) (good room) (by decide) Limit.Peak.active.1 support run

end RCompress.Brotli.Run.Extreme
