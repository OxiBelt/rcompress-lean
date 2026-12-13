import RCompress.Experiments.PrefixPeak
import RCompress.Formats.Brotli.PhraseStream

namespace RCompress.Brotli.Limit.Peak
open Wire PrefixCode Run Run.Aux

def pair (n i : Nat) := List.replicate i 0 ++ [1] ++ List.replicate (n-i-2) 0 ++ [1]

def explicit (ws : List Nat) : Write.Book :=
  ⟨bits ws,word .shorterFirst ws⟩

def twin (n i : Nat) := explicit (pair n i)

theorem count (n i : Nat) (small : i+1 < n) : (pair n i).length = n := by
  simp [pair];omega

theorem paired {n i : Nat} (small : i+1 < n) : Input n (pair n i) := by
  have bound : ∀ d ∈ pair n i, d ≤ 15 := by simp [pair];grind
  refine ⟨Nat.le_of_eq (count _ _ small),bound,?_,by rw [Closed,pair,List.getLast?_append];simp⟩
  rw [← mass_eq bound]
  simp [mass,pair,List.map_replicate,cost]

theorem left {n i : Nat} : width (pair n i) i = 1 := by
  rw [width,pair,List.append_assoc,List.append_assoc,
    List.getElem?_append_right (by simp)]
  simp

theorem right {n i : Nat} (small : i+1 < n) : width (pair n i) (n-1) = 1 := by
  rw [width,pair,List.getElem?_append_right (by simp;omega)]
  simp;rw [show n-1-(i+(n-i-2+1)) = 0 by omega];rfl

theorem transmits {n i : Nat} (small : i+1 < n) {events : List Nat}
    (ok : ∀ j ∈ events, j = i ∨ j = n-1) :
    (twin n i).Sends n events := by
  refine ⟨_,(sharp (paired small)).1,?_⟩
  intro j hit
  have active : width (pair n i) j = 1 := by
    rcases ok _ hit with rfl|rfl
    · exact left
    · exact right small
  exact ⟨show 0 < width (pair n i) j by rw [active];decide,rfl⟩

theorem length {n i : Nat} (small : i+1 < n) : (twin n i).bits.length = allowance n :=
  (sharp (paired small)).2.trans (congrArg allowance (count _ _ small))

end RCompress.Brotli.Limit.Peak
