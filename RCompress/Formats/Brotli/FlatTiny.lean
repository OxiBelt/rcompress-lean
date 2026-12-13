import RCompress.Formats.Brotli.FlatDirect

namespace RCompress.Brotli.Run.FlatCost
open Wire PrefixCode Collapse Aux

def tiny (limit d : Nat) := low 2 1 ++ simpleBits limit (List.range (2^d)) false
def tinyFee (limit d : Nat) := 4 + 2^d*alphabetBits limit + (if 2^d = 4 then 1 else 0)

variable {limit d k : Nat} {c : Code} {xs : Bits}

theorem tiny_size (limit d : Nat) : (tiny limit d).length = tinyFee limit d := by
  simp only [tiny,tinyFee,simpleBits,List.length_append,low_length,putFields_len,List.length_range]
  split <;> simp <;> omega

theorem capacity (pos : 0 < d) (hi : d ≤ 15) (room : 2^d ≤ limit) : Input limit (flat d) := by
  obtain ⟨fit,full⟩ := filled pos hi
  exact ⟨by simpa [flat] using room,fit.2,full,by simp [Closed,flat,List.getLast?_replicate,Nat.ne_of_gt pos]⟩

theorem collapse_book (pos : 0 < d) (hi : d ≤ 15) :
    Canonical (.regular (directAlphabet d pos)) (flat d) := by
  obtain ⟨_,_,eq⟩ := complete_inv (actual pos hi)
  rw [eq]
  exact fun _ => ⟨Iff.rfl,rfl⟩

theorem assigned_flat (pos : 0 < d) (hi : d ≤ 2) (room : 2^d ≤ limit) :
    assignSimple limit (List.range (2^d)) false = paddedTo limit (flat d) := by
  have same : simpleLengths (List.range (2^d)).length false = flat d := by
    rcases (show d = 1 ∨ d = 2 by omega) with rfl|rfl <;> rfl
  rw [assignSimple,same,paddedTo,← padded (by simpa [flat] using room : (flat d).length ≤ limit)]
  apply List.map_congr_left
  intro i _
  by_cases active : i < 2^d
  · have eq := (List.nodup_range (n := 2^d)).idxOf_getElem i (by simpa using active)
    rw [List.getElem_range] at eq
    rw [eq];rfl
  · have gone : i ∉ List.range (2^d) := by simpa using active
    simp [List.idxOf_eq_length gone,width,flat,active]

theorem tiny_read (pos : 0 < d) (hi : d ≤ 2) (room : 2^d ≤ limit) :
    (prefixCode limit).accepts (.regular (directAlphabet d pos)) (tiny limit d) := by
  have eq := assigned_flat pos hi room
  have level : used (flat d) 3 = 2^3 := by
    rcases (show d = 1 ∨ d = 2 by omega) with rfl|rfl <;> decide +kernel
  let ys := paddedTo limit (flat d)
  have full : used ys 3 = 2^3 := by rw [show ys = paddedTo limit (flat d) by rfl,used_pad,level]
  have fit : Fits ys 3 := by
    refine ⟨Nat.le_of_eq full,?_⟩
    intro k m
    rcases List.mem_append.mp m with live|extra
    · rw [List.eq_of_mem_replicate live];omega
    · rw [List.eq_of_mem_replicate extra];decide
  let ids := List.range (2^d)
  have count : 2 ≤ ids.length ∧ ids.length ≤ 4 := by
    rcases (show d = 1 ∨ d = 2 by omega) with rfl|rfl <;> decide
  have each : ∀ i ∈ ids, i < limit := fun _ h => Nat.lt_of_lt_of_le (List.mem_range.mp h) room
  have root : simpleBook limit ids false = some (.regular (fastBook .shorterFirst ys fit)) := by
    have ok : ids.Nodup ∧ ids.all (· < limit) = true :=
      ⟨List.nodup_range,List.all_eq_true.mpr fun i m => decide_eq_true (each i m)⟩
    rw [simpleBook,ite_eq_left ok]
    rw [show assignSimple limit ids false = ys from eq,complete,dite_eq_left fit,ite_eq_left full]
    intro x e
    simp [e] at count
  have matchCode : fastBook .shorterFirst ys fit = directAlphabet d pos := by
    have can := collapse_book pos (by omega : d ≤ 15)
    exact sameAlphabet (fun i => by
      change 0 < width (paddedTo limit (flat d)) i ↔ _
      rw [width_pad];exact (can i).1.symm)
      (fun i => (word_pad _ _ i).trans (can i).2.symm)
  rw [matchCode] at root
  have yes := read_simple ⟨by omega,count.2⟩ (fun _ => rfl) each root []
  rw [List.append_nil] at yes
  exact accept_of_run yes

end RCompress.Brotli.Run.FlatCost
