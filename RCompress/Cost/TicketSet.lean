import RCompress.Algorithms.TicketEngine
import RCompress.Cost.BurstFloor

namespace RCompress.Brotli.Encode.Optimal.Burst.Columns
open Cache

def neighbor (r : Recent) :=
  if r.last = r.second then [] else around 1 10 r.second r.last

def requests (m : Config) (r : Recent) :=
  [1,2,3,(numeric m.params r.last).code] ++ neighbor r

theorem size (m : Config) (r : Recent) :
    4 ≤ (requests m r).length ∧ (requests m r).length ≤ 5 := by
  have h := Encode.one 1 10 r.second r.last
  simp only [requests,List.length_append,List.length_cons,List.length_nil,neighbor]
  split <;> simp_all <;> omega

theorem adjusted {r : Recent} {k : Nat} (hit : k ∈ neighbor r) : 10 ≤ k ∧ k < 16 := by
  unfold neighbor at hit
  split at hit
  · contradiction
  · unfold around at hit
    split at hit
    · contradiction
    · split at hit <;> split at hit <;> simp at hit <;> omega

theorem second (r : Recent) (i : Slot) :
    (view r i).second = r.last ∨ (view r i).second = r.second := by
  rcases cases8 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact .inl rfl | exact .inr rfl

theorem covered {k : Nat} (r : Recent) :
    k ∈ [1,2,3] ++ neighbor r ↔ k ≠ 0 ∧ ∃ i : Slot, k ∈ aliasCodes (view r i) r.last := by
  have on (a b : Nat) : around a b r.last r.last = [a] := by simp [around]
  have own : aliasCodes (view r 0) r.last = [0,1,2,3] := by
    change aliasCodes ⟨r.last,r.last,r.last,r.last⟩ r.last = _
    simp [aliasCodes,on]
  constructor
  · intro hit
    rcases List.mem_append.mp hit with base|side
    · exact ⟨by simp at base;omega,0,by rw [own];exact List.mem_cons_of_mem _ base⟩
    · have := adjusted side
      refine ⟨by omega,7,?_⟩
      unfold neighbor at side
      split at side
      · contradiction
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ side))
  · rintro ⟨pos,i,hit⟩
    rw [aliasCodes,Cache.first,on,List.mem_append,List.mem_append,List.mem_append] at hit
    rcases hit with ((first|side)|third)|fourth
    · simp at first;contradiction
    · have eq : k = 1 ∨ k ∈ neighbor r := by
        rcases second r i with a|a
        · rw [a,on] at side;exact Or.inl (List.mem_singleton.mp side)
        · rw [a] at side;unfold neighbor
          split
          next h => rw [← h,on] at side;exact Or.inl (List.mem_singleton.mp side)
          next => exact .inr side
      simp;grind
    · split at third <;> simp_all
    · split at fourth <;> simp_all

theorem unique (m : Config) (r : Recent) (large : 16 ≤ (numeric m.params r.last).code) :
    (requests m r).Nodup := by
  have small : (neighbor r).length ≤ 1 := by
    unfold neighbor;split
    · decide
    · exact Encode.one ..
  have simple : (neighbor r).Nodup := by
    generalize neighbor r = ns at small ⊢
    match ns with
    | [] | [_] => simp
    | _::_::_ => simp at small
  have far (k : Nat) (mem : k ∈ neighbor r) := adjusted mem
  simp [requests,simple]
  grind

theorem complete (m : Config) (r : Recent) (large : 16 ≤ (numeric m.params r.last).code)
    (k : Nat) :
    k ∈ requests m r ↔
      k ≠ 0 ∧ ∃ i : Slot, ∃ j ∈ aliases m (view r i) r.last, j.code = k := by
  have codes (i : Slot) :
      (∃ j ∈ aliases m (view r i) r.last, j.code = k) ↔
      k ∈ aliasCodes (view r i) r.last ∨ k = (numeric m.params r.last).code := by
    rw [← List.mem_map]
    simp [aliases,List.map_map,Function.comp_def]
  have eq : k ∈ requests m r ↔ k ∈ [1,2,3] ++ neighbor r ∨ k = (numeric m.params r.last).code :=
    by simp [requests];grind
  rw [eq,covered]
  simp only [codes,exists_or]
  constructor
  · rintro (h|rfl)
    · exact ⟨h.1,.inl h.2⟩
    · exact ⟨by omega,.inr ⟨0,rfl⟩⟩
  · rintro ⟨nz,h|⟨_,h⟩⟩
    · exact .inl ⟨nz,h⟩
    · exact .inr h

theorem five : (requests {} ⟨4,5,4,11⟩).length = 5 := by decide +kernel

end RCompress.Brotli.Encode.Optimal.Burst.Columns
