import RCompress.Formats.Container.RegionDirectory

namespace RCompress.Container.Access

def chargeAt (w k : Nat) (a : Array UInt8) (ptr : Nat) : Option Nat := do
  let (_,r) ← (fromOffset a ptr).entries
  debit w r k

variable {a : Array UInt8} {w k left ptr : Nat}

theorem charge_iff (nonzero : ptr ≠ 0) :
    chargeAt w k a ptr = some left ↔
      ∃ d rs, seek a ptr = some (some d) ∧ rows d = some rs ∧ volume rs+left = k := by
  constructor
  · intro hit
    obtain ⟨⟨repeated,r⟩,read,paid⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨rs,all,eq⟩ := debit_iff.mp paid
    obtain ⟨es,word,ready⟩ := items_iff.mp all
    exact ⟨⟨repeated,es⟩,rs,(seek_iff nonzero).mpr ⟨r,read,word⟩,ready,eq⟩
  · rintro ⟨d,rs,got,ready,eq⟩
    obtain ⟨r,read,items⟩ := (seek_iff nonzero).mp got
    exact Option.bind_eq_some_iff.mpr
      ⟨_,read,debit_iff.mpr ⟨rs,items_iff.mpr ⟨_,items,ready⟩,eq⟩⟩

def guardAt (w k : Nat) (a : Array UInt8) (ptr : Nat) :=
  ptr == 0 || (chargeAt w k a ptr).isSome

def enough (k : Nat) : Option (Option Directory) → Bool
  | none => false
  | some none => true
  | some (some d) => match rows d with
    | none => false
    | some rs => decide (volume rs ≤ k)

theorem exactly (w k : Nat) (a : Array UInt8) (ptr : Nat) :
    guardAt w k a ptr = enough k (seek a ptr) := by
  by_cases zero : ptr = 0
  · subst ptr;rfl
  have miss : seek a ptr ≠ some none := by
    rw [seek,ite_eq_right zero]
    intro hit
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp hit
    split at done <;> cases done
  apply Bool.eq_iff_iff.mpr
  simp only [guardAt,Bool.or_eq_true,beq_iff_eq,zero,false_or,
    Option.isSome_iff_exists,charge_iff zero]
  constructor
  · rintro ⟨_,d,rs,hit,ready,eq⟩
    rw [hit,enough,ready]
    simp;omega
  · intro hit
    cases see : seek a ptr with
    | none => rw [see] at hit;contradiction
    | some d =>
      cases d with
      | none => contradiction
      | some d =>
        rw [see,enough] at hit
        cases got : rows d with
        | none => rw [got] at hit;contradiction
        | some rs =>
          rw [got] at hit
          have le : volume rs ≤ k := of_decide_eq_true hit
          exact ⟨k-volume rs,d,rs,rfl,got,by omega⟩

end RCompress.Container.Access
