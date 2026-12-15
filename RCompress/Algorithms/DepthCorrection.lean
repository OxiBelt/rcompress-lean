import RCompress.Prefix.PayDeficit

namespace RCompress.PrefixCode.Bid.Repair

def compare (x y : Option Move) :=
  (x.toList ++ (y.map Move.next).toList).minOn? Move.fee

def best (b h : Nat) : List Nat → List Nat → Option Move
  | f::fs,d::ds => compare (offer b h f d) (best b h fs ds)
  | _,_ => none

variable {b h : Nat} {fs ls : List Nat} {m : Move}

theorem sound (hit : best b h fs ls = some m) : Single b h fs ls m := by
  induction fs generalizing ls m with
  | nil => cases ls <;> contradiction
  | cons f fs ih =>
    cases ls with
    | nil => contradiction
    | cons d ds =>
      rw [best,compare] at hit
      rcases List.mem_append.mp (List.minOn?_mem hit) with head|tail
      · exact available (Option.mem_toList.mp head)
      · obtain ⟨z,got,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp tail)
        exact .skip _ _ (ih got)

theorem minimal_fee (debt : 0 < h) (valid : Single b h fs ls m) :
    ∃ chosen, best b h fs ls = some chosen ∧ chosen.fee ≤ m.fee := by
  induction valid with
  | @now fs ds f d e lo hi enough =>
    obtain ⟨x,hit,le⟩ := offer_le debt enough f
    have mem : x ∈ (offer b h f d).toList ++ ((best b h fs ds).map Move.next).toList :=
      List.mem_append.mpr (.inl (Option.mem_toList.mpr hit))
    exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem),
      Nat.le_trans (List.apply_minOn_le_of_mem (f := Move.fee) mem) le⟩
  | @skip fs ds m f d _ ih =>
    obtain ⟨x,hit,le⟩ := ih
    have mem : x.next ∈ (offer b h f d).toList ++ ((best b h fs ds).map Move.next).toList :=
      List.mem_append.mpr (.inr (Option.mem_toList.mpr (by rw [hit];rfl)))
    exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem),
      Nat.le_trans (List.apply_minOn_le_of_mem (f := Move.fee) mem) le⟩

theorem failure (debt : 0 < h) :
    best b h fs ls = none ↔ ¬∃ m, Single b h fs ls m := by
  constructor
  · rintro no ⟨m,valid⟩
    obtain ⟨_,hit,_⟩ := minimal_fee debt valid
    rw [no] at hit;contradiction
  · intro noneFound
    cases h : best b h fs ls with
    | none => rfl
    | some m => exact False.elim (noneFound ⟨_,sound h⟩)

end RCompress.PrefixCode.Bid.Repair
