import RCompress.Experiments.ChainWitness
import RCompress.Experiments.TallWire

namespace RCompress.Brotli.Run.Extreme.Controls
open Wire Aux Limit.Peak Encode PrefixCode

def config : Config := ⟨0,0⟩

structure Target where
  value : Nat
  copies : Nat
  zeros : Nat
  tail : List Nat

def a : Target := ⟨9,343,75,[2,4,6]⟩
def b : Target := ⟨7,87,587,[2,4]⟩

def Target.widths (t : Target) :=
  [t.value] ++ (List.replicate t.copies t.value ++ (List.replicate t.zeros 0 ++ t.tail))
def Target.program (t : Target) :=
  [Op.mk t.value 0] ++ (chain t.value (digits 4 t.copies) ++ (chain 0 (digits 8 t.zeros) ++ plain t.tail))

structure Ready (t : Target) : Prop where
  fits : Input 704 t.widths
  positive : 0 < t.value
  long : 8 ≤ t.copies
  zeros : 3 ≤ t.zeros

theorem ready : Ready a ∧ Ready b := by
  have fitA : ∀ i ∈ a.widths, i ≤ 15 := by
    simp only [Target.widths,a,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil];grind
  have fitB : ∀ i ∈ b.widths, i ≤ 15 := by
    simp only [Target.widths,b,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil];grind
  refine ⟨⟨⟨?_,fitA,?_,?_⟩,by decide,by decide,by decide⟩,
     ⟨⟨?_,fitB,?_,?_⟩,by decide,by decide,by decide⟩⟩
  · simp only [Target.widths,a,List.length_append,List.length_replicate];decide
  · rw [← mass_eq fitA]
    simp only [Target.widths,a,List.singleton_append,mass,List.map_cons,List.map_append,
      List.map_replicate,List.sum_cons,List.sum_append,List.sum_replicate_nat]
    rfl
  · simp only [Target.widths,a,Closed,List.getLast?_append];decide +kernel
  · simp only [Target.widths,b,List.length_append,List.length_replicate];decide
  · rw [← mass_eq fitB]
    simp only [Target.widths,b,List.singleton_append,mass,List.map_cons,List.map_append,
      List.map_replicate,List.sum_cons,List.sum_append,List.sum_replicate_nat]
    rfl
  · simp only [Target.widths,b,Closed,List.getLast?_append];decide +kernel

variable {t : Target}

theorem run (ok : Ready t) : ∃ next, Expands {} t.program t.widths next := by
  have nz : t.value ≠ 0 := Nat.ne_of_gt ok.positive
  have bounded := ok.fits.bound
  simp only [Target.widths,List.forall_mem_append,List.forall_mem_singleton] at bounded
  have tag : Run.tag t.value = 16 := by simp [Run.tag,nz]
  have digs : Digits (radix (Run.tag t.value)) (digits 4 t.copies) t.copies := by
    rw [tag];exact digits_spec (by decide) _ (Nat.le_trans (by decide) ok.long)
  have first : Expands {} [⟨t.value,0⟩] [t.value] ⟨t.value,0,0⟩ := by
    simpa [cleared,anchor,nz] using literal ({} : Repetition) bounded.1
  have next := chain_ok (r := ⟨t.value,0,0⟩) bounded.1 (by rw [tag];exact (by decide : 0 ≠ 16)) (fun _ => rfl) digs
  have zeros := chain_ok (w := 0) (r := ⟨t.value,Run.tag t.value,t.copies⟩)
    (by decide) (by simp [Run.tag,nz]) (by simp) (digits_spec (by decide) _ ok.zeros)
  obtain ⟨_,_,_,endAt⟩ := plain_ok bounded.2.2.2 ⟨t.value,17,t.zeros⟩
  exact ⟨_,first.append (next.append (zeros.append endAt))⟩

end RCompress.Brotli.Run.Extreme.Controls
