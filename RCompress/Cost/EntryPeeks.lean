import RCompress.Algorithms.EntryRetain

namespace RCompress.Container.Access
open Wire

variable {s : Region} {r : Row} {n w : Nat}

theorem complete_size (ok : Complete s r n) : 5 ≤ n ∧ n ≤ 617 ∧ n ≤ s.count := by
  obtain ⟨_,_,⟨_,item,copy⟩,rfl,eq⟩ := ok
  have len := congrArg List.length eq
  rw [Region.count_eq,List.length_append] at len
  have := entry_width item copy
  omega

/-- Count requested bytes for a successful retained-prefix probe.
    A zero-length follow-up contributes nothing. -/
def bytesRead (s : Region) (w n : Nat) :=
  (s.sample w).length+((s.advance w).sample (n-w)).length

def charge (remaining w n : Nat) := max n (min remaining w)

theorem price (ok : Complete s r n) (w : Nat) :
    bytesRead s w n = charge s.count w n := by
  have := complete_size ok
  simp only [bytesRead,Region.sample_eq,List.length_take,Region.count_eq]
  change min w s.count + min (n-w) (s.count-w) = _
  unfold charge;omega

theorem wide_price (ok : Complete s r n) :
    charge s.count 617 n = (s.sample 617).length := by
  have := complete_size ok
  rw [charge,Region.sample_eq,List.length_take,Region.count_eq];omega

theorem stage_price {d len : Nat} (head : 2 ≤ d ∧ d ≤ 18) (lenOk : n = d+len)
    (room : n ≤ s.count) :
    let paid := (s.sample 18).length+((s.advance d).sample len).length
    charge s.count 18 n ≤ paid ∧ paid ≤ charge s.count 18 n+16 := by
  simp only [charge,Region.sample_eq,List.length_take,Region.count_eq]
  change _ ≤ min 18 s.count + min len (s.count-d) ∧
    min 18 s.count + min len (s.count-d) ≤ _
  omega

theorem options (ok : Complete s r n) (enough : 18 ≤ w) (bounded : w ≤ 617) :
    n ≤ bytesRead s 18 n ∧ bytesRead s 18 n ≤ bytesRead s w n ∧
    bytesRead s w n ≤ (s.sample 617).length := by
  rw [price ok,price ok,← wide_price ok]
  unfold charge;omega

end RCompress.Container.Access
