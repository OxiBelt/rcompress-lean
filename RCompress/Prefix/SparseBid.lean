import RCompress.Prefix.Histogram
import RCompress.Cost.GapDecision

namespace RCompress.PrefixCode.Bid

def sparse (ws : List Nat) (b : Nat) :=
  let xs := PM.active ws
  if 2 ≤ xs.length then PM.insertZeros ws (build b xs)
  else PM.sparse ws b

variable {ws ls : List Nat} {b : Nat}

theorem source (depth : 0 < b) (room : (PM.active ws).length ≤ 2^b)
    (many : 2 ≤ (PM.active ws).length) : Source b (PM.active ws) :=
  ⟨depth,fun _ mem => of_decide_eq_true (List.mem_filter.mp mem).2,many,room⟩

theorem sparse_ok (depth : 0 < b) (room : (PM.active ws).length ≤ 2^b) :
    PM.Sparse ws (sparse ws b) b := by
  rw [sparse]
  split
  next many =>
    have ready := complete (source depth room many)
    obtain ⟨eq,_,legal,_⟩ := PM.reinsert (weights := ws) ready.size b
    have full := eq.trans ready.filled
    refine ⟨PM.insert_length ..,⟨Nat.le_of_eq full,?_⟩,
      PM.insert_support ready.size (fun _ h => (ready.active _ h).1),Or.inl full⟩
    intro d mem
    rcases legal d mem with rfl|live
    · exact Nat.zero_le _
    · exact (ready.active _ live).2
  next => exact PM.sparse_ok depth room

end RCompress.PrefixCode.Bid
