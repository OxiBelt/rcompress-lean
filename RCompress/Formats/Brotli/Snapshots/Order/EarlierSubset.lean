import RCompress.Formats.Brotli.Snapshots.Order.OrdinalSet

import RCompress.Algorithms.Waves.ProbePopulations

namespace RCompress.Brotli.Snapshots.OrderDP

def drop (m i : Nat) := m ^^^ 2^i

theorem earlier {m n i : Nat} (on : i ∈ members n m) :
    drop m i < m ∧ members n (drop m i) = (members n m).erase i := by
  have hit := (present.mp on).2
  refine ⟨LZ.Wave.Joint.Probe.Normal.DP.descends hit,?_⟩
  rw [(unique n m).erase_eq_filter]
  unfold members
  rw [List.filter_filter]
  apply List.filter_congr
  intro j _
  by_cases eq : i = j
  · subst j;simp [drop,hit]
  · simp [drop,Nat.testBit_two_pow_of_ne eq,Ne.symm eq]

theorem addBack {m n i : Nat} (h : i ∈ members n m) :
    (i :: members n (drop m i)).Perm (members n m) := by
  rw [(earlier h).2]
  exact (List.perm_cons_erase h).symm

theorem remove {m n i : Nat} {ys : List Nat} (h : (i::ys).Perm (members n m)) :
    i ∈ members n m ∧ ys.Perm (members n (drop m i)) := by
  have hit := h.mem_iff.mp List.mem_cons_self
  exact ⟨hit,(h.trans (addBack hit).symm).cons_inv⟩

theorem empty {n m : Nat} (small : m < 2^n) :
    members n m = [] ↔ m = 0 := by
  constructor
  · intro h;rw [←decoded small,h];rfl
  · rintro rfl;simp [members]

theorem eraseIndex {xs : List Nat} (nd : xs.Nodup) {i : Nat} (h : i ∈ xs) :
    key (xs.erase i) = drop (key xs) i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases e : i = j
  · subst j
    simp [drop,(bit xs i).mpr h]
    exact Bool.eq_false_iff.mpr fun hx => nd.not_mem_erase ((bit ..).mp hx)
  · apply Bool.eq_iff_iff.mpr
    simp [drop,bit,Nat.testBit_two_pow_of_ne e,List.mem_erase_of_ne (Ne.symm e)]

end RCompress.Brotli.Snapshots.OrderDP
