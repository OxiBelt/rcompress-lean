import RCompress.Experiments.HazardTrace

namespace RCompress.LZ.Demand.Hazard
open Std

theorem topPair {d l cap : Nat} (pos : 0 < d) (enough : 3 ≤ l) :
    (solve cap d (twin d l) (last (d+l+3))).plan =
      [⟨d,.copy d l,l⟩,⟨d,.copy d l,l-1⟩,⟨d+l,.copy 1 3,3⟩] := by
  let z : Script := ⟨last (d+l+3),[]⟩
  let t := advance cap (d+l) (.copy 1 3) z
  have a : (carve (d+l) z.need).2 = [d+l+3] := by
    rw [pop (last_iff.mpr rfl) (fun _ x => Nat.le_of_eq (last_iff.mp x)) (by omega)]
    rw [stop (by simp [TreeSet.mem_erase,last_iff];grind)]
  have inputs (i : Nat) : i ∈ t.need ↔ i = d+l-1 ∨ i = d+l := by
    simp [t,grows,z,last_iff,atPos,Query.needs];omega
  have b : (carve d t.need).2 = [d+l,d+l-1] := by
    rw [pop ((inputs _).mpr (.inr rfl)) (by simp only [inputs];omega) (by omega)]
    have e (i : Nat) : i ∈ t.need.erase (d+l) ↔ i = d+l-1 := by
      simp [TreeSet.mem_erase,inputs];omega
    rw [pop ((e _).mpr rfl) (by simp only [e];omega) (by omega)]
    rw [stop (by simp [TreeSet.mem_erase,inputs];omega)]
  rw [twin,cons,cons,nil]
  change (advance cap d (.copy d l) t).plan = _
  have endAt : t.plan = [⟨d+l,.copy 1 3,3⟩] := by
    simp only [t,advance,a,List.map_singleton,atPos,Nat.add_sub_cancel_left];rfl
  simp only [advance,b,endAt,List.map_cons,List.map_nil,atPos,Nat.add_sub_cancel_left,
    show d+l-1-d = l-1 by omega]
  rfl

end RCompress.LZ.Demand.Hazard
