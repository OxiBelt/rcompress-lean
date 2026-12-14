import RCompress.Algorithms.IndexedGuard

namespace RCompress.Container.Access

def attemptsAt (w k : Nat) (a : Array UInt8) (ptr : Nat) :=
  match (fromOffset a ptr).entries with
  | some (_,s) => calls w s k
  | none => 0

variable {a : Array UInt8} {ptr w k : Nat} {d : Directory} {rs : List Row}

theorem exact_calls (positive : ptr ≠ 0) (found : seek a ptr = some (some d))
    (read : rows d = some rs) :
    attemptsAt w k a ptr = visits k rs := by
  obtain ⟨s,head,fields⟩ := (seek_iff positive).mp found
  have ok : Items rs s.bytes := items_iff.mpr ⟨d.entries,fields,read⟩
  rw [attemptsAt,head]
  exact matched ok rfl w k

theorem attempts_cap (a : Array UInt8) (ptr w k : Nat) :
    attemptsAt w k a ptr ≤ (a.size+4)/5 := by
  rw [attemptsAt]
  split
  next _ s hit =>
    obtain ⟨_,_,_,_,_,eq⟩ := (Region.entries_iff (items := s.bytes)).mp ⟨s,hit,rfl⟩
    have len := congrArg List.length eq
    rw [from_eq] at len
    simp only [List.length_drop,Array.length_toList,List.length_append,List.length_cons,
      Region.count_eq] at len
    have := bound w s k
    omega
  next => exact Nat.zero_le _

theorem first_excess (positive : ptr ≠ 0) (found : seek a ptr = some (some d))
    (read : rows d = some rs) {i : Nat}
    (present : i < rs.length) (prefixOk : volume (rs.take i) ≤ k)
    (more : k < volume (rs.take (i+1))) :
    attemptsAt w k a ptr = i+1 := by
  rw [exact_calls positive found read]
  have left := (visited k i rs).mpr ⟨present,prefixOk⟩
  have right := visited k (i+1) rs
  omega

end RCompress.Container.Access
