import RCompress.Spec.BurstActions

namespace RCompress.Brotli.Encode.Optimal.Burst
open Cache

def Act.price (p : Toll) (i : Slot) : Act → Option Nat
  | .hold _ => some 0
  | .push _ => p i

def Act.over (p : Toll) (t : Count) : Act → Option Nat
  | .hold _ => some 0
  | .push _ => excess p t

variable {m : Config} {p : Rates} {r : Recent} {i : Slot} {s : Item}
  {q : Packet} {w k n : Nat} {j : Index} {z : Recent} {a : Act}

theorem charge (p : Toll) (i : Slot) (t : Count) (a : Act) :
    plus (a.price p i) (rent p (a.next i) t) =
      plus (rent p i (a.change t)) (a.over p t) := by
  cases a with
  | push => exact roll ..
  | hold =>
    simp only [Act.price,Act.next,Act.change,Act.over]
    cases rent p i t <;> simp [plus]

theorem stepOK (width : legal w) (ok : Feasible w (s.part r.last)) (hit : a ∈ menu s)
    (fixed : a.rate m p = some k) (ticket : a.price (bill (memo m p r)) i = some n) :
    let q := a.packet (memo m p r) i
    Spells m.params (view r i) (s.part r.last) q (view r (a.next i)) ∧
      fare m p q = some (k+n) := by
  rcases List.mem_cons.mp hit with rfl|mem
  · exact ⟨pushOK width ok ticket,
      (breakdown s _).trans <| plus_iff.mpr ⟨_,_,fixed,(fromBill ticket).2.2,rfl⟩⟩
  · obtain ⟨q,held,rfl⟩ := List.mem_map.mp mem
    have zero : 0 = n := Option.some.inj ticket
    rw [← zero]
    exact ⟨holdOK width ok held _ _,fixed⟩

theorem stepCovers (width : legal w) (ok : Feasible w (s.part r.last))
    (spell : Spells m.params (view r i) (s.part r.last) q z)
    (priced : fare m p q = some k) :
    ∃ a ∈ menu s, ∃ y h, a.rate m p = some y ∧ a.price (bill (memo m p r)) i = some h ∧
      y+h ≤ k ∧ z = view r (a.next i) := by
  have next := spell.finish
  rw [next] at spell
  have hit := (copy_exact width ok).mpr spell
  have hold (mem : q ∈ holds s) (stay : z = view r i) :
      ∃ a ∈ menu s, ∃ y h, a.rate m p = some y ∧ a.price (bill (memo m p r)) i = some h ∧
      y+h ≤ k ∧ z = view r (a.next i) :=
    ⟨.hold q,List.mem_cons_of_mem _ (List.mem_map_of_mem mem),k,0,priced,rfl,Nat.le_refl _,stay⟩
  rw [copyMenu,Cache.first,beq_self_eq_true,Bool.true_and,List.mem_append] at hit
  rcases hit with hidden|seen
  · apply hold (List.mem_append_left _ hidden)
    split at hidden
    · rw [next,List.mem_singleton.mp hidden];rfl
    · contradiction
  · obtain ⟨j,valid,rfl⟩ := List.mem_map.mp seen
    by_cases zero : j.code = 0
    · have recd := (alias_iff width ok.1 ok.2.1).mp valid
      have eq : j = ⟨0,0⟩ := by
        have extra := (Index.short recd (by omega)).2.1
        cases j;congr
      apply hold _ (by rw [next,eq];rfl)
      rw [eq]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · rw [breakdown s j] at priced
      obtain ⟨y,h,base,alt,rfl⟩ := plus_iff.mp priced
      obtain ⟨n,low,ticket⟩ := optimalBill zero valid alt
      exact ⟨.push s,List.mem_cons_self ..,y,n,base,ticket,Nat.add_le_add_left low _,
        next.trans (pushed r i zero)⟩

end RCompress.Brotli.Encode.Optimal.Burst
