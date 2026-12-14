import RCompress.Cost.ZstdJumpExamples
import RCompress.Formats.Zstd.HeaderSteps
import RCompress.Cost.AllSavings

namespace RCompress.Zstd.Retarget.Archive
open SeriesCost Events

def rise (i : Nat) := mandatory (1025+i)
def steps (n : Nat) := (List.range n).map rise

def unit (i : Nat) : Drop := ⟨1025+i,1⟩

variable {i n : Nat}

theorem profile_rise (le : 1025+i ≤ httpMax) :
    ∃ b, row fee (rise i).options = some ⟨1024,b,[unit i]⟩ := by
  let q : Request := ⟨1024,httpMax,1025+i,0,false⟩
  have valid : 1025+i < 2^64 := by unfold httpMax at le; omega
  have grid : target q .counted = 1024 := by
    change windowSize (Grid.ceiling 1024) = 1024
    decide +kernel
  have multi : Feasible q .counted :=
    ⟨by change 0 < 2^32; decide,.inr valid,.inr (by change Grid.ceiling 1024 < 256; decide),
      by rw [grid]; exact Nat.le_refl _,by rw [grid]; change 1024 ≤ httpMax; decide⟩
  have single : Feasible q .segment :=
    ⟨by change 0 < 2^32; decide,.inr valid,.inl rfl,by change 1024 ≤ 1025+i;omega,le⟩
  have opts : (rise i).options = [encode q .counted,encode q .segment] := by
    change menu q (preserve (some q.count)) = _
    have which : Retarget.multi (preserve (some q.count)) = .counted := rfl
    rw [menu,which]
    simp only [List.filterMap_cons,List.filterMap_nil,option,ite_eq_left
      (show preserve (some q.count) .counted = true ∧ Feasible q .counted from ⟨rfl,multi⟩),
      ite_eq_left (show preserve (some q.count) .segment = true ∧ Feasible q .segment
        from ⟨rfl,single⟩)]
  have a : (fee (encode q .counted)).peak = 1024 := (encode_window multi.2.1).trans grid
  have b : (fee (encode q .segment)).peak = 1025+i := encode_window single.2.1
  have gain := (sizes q).1
  have val : countedSaving q.count = 1 := by
    change countedSaving (1025+i) = 1
    rw [countedSaving,ite_eq_right (by omega)]
  rw [val] at gain
  refine ⟨(fee (encode q .segment)).bytes,?_⟩
  rw [opts]
  simp only [row,ordered,a,b,gain,unit]
  rw [ite_eq_left (by omega : 1024 ≤ 1025+i)]
  simp

theorem report {is : List Nat} (ok : ∀ i ∈ is, 1025+i ≤ httpMax) :
    ∃ s, build fee ((is.map rise).map Task.options) = some s ∧
      s.low ≤ 1024 ∧ s.events = is.map unit := by
  induction is with
  | nil => exact ⟨_,rfl,Nat.zero_le _,rfl⟩
  | cons i is ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨b,r⟩ := profile_rise head
    obtain ⟨s,t,lo,es⟩ := ih tail
    refine ⟨merge ⟨1024,b,[unit i]⟩ s,?_,Nat.max_le.mpr ⟨Nat.le_refl _,lo⟩,?_⟩
    · simp only [List.map_cons,build,r,t,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    · simp [merge,es]

theorem attainable (room : n+1024 ≤ httpMax) : (quick (steps n)).length = n+1 := by
  have possible : ∀ i ∈ List.range n, 1025+i ≤ httpMax := by
    intro i mem; have := List.mem_range.mp mem; omega
  obtain ⟨s,found,lo,es⟩ := report possible
  have real : Positive s.low s.events := by
    rw [es]
    intro e mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    simp only [unit]; omega
  have unique : (s.events.map Drop.peak).Nodup := by
    rw [es,List.Nodup,List.pairwise_map,List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun {i j} lt => by simp [unit]; omega)
  have result : (Archive.sweep (steps n)).length = n+1 := by
    rw [sweep,Events.frontier,steps,found,Option.map_some,Option.getD_some,all_savings real unique,
      es,List.length_map,List.length_range]
  by_cases zero : n = 0
  · subst n; decide +kernel
  have no : ¬(steps n).all Task.shared = true := by
    intro yes
    have := List.all_eq_true.mp yes (rise 0)
      (List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩)
    contradiction
  rw [quick,ite_eq_right no,result]

end RCompress.Zstd.Retarget.Archive
