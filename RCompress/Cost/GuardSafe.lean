import RCompress.Algorithms.GuardWitness

namespace RCompress.Deflate.Screen.Residual
open LZ

/-- Every representative has a legal expansion from one shared
    preset length, irrespective of its contents. -/
def Local : Token → Prop
  | .lit _ => True
  | .copy d n => 0 < d ∧ d ≤ 257 ∧ n = 3

theorem localModel (a b c e : Nat) (small : e < 8) :
    ∀ t ∈ model a b c e, Local t := by
  have g := representative small
  intro t ht
  simp only [model,List.mem_append,List.mem_replicate] at ht
  rcases ht with (⟨_,rfl⟩|⟨_,rfl⟩)|hit
  · trivial
  · trivial
  rw [copies] at hit
  split at hit
  next => contradiction
  next =>
    rcases List.mem_cons.mp hit with eq|m
    · rw [eq];exact ⟨g.1,g.2.1,rfl⟩
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp m
      exact ⟨by decide,by decide,rfl⟩

theorem regular (s : Meter) : ∀ t ∈ realize s, Local t :=
  localModel _ _ _ _ (Nat.mod_lt _ (by decide))

theorem localExpansion {ts : List Token} (ok : ∀ t ∈ ts, Local t) {h : Bytes}
    (le : 257 ≤ h.length) : ∃ x, Expands limits h ts x := by
  induction ts generalizing h with
  | nil => exact ⟨[],.nil _⟩
  | cons t ts ih =>
    obtain ⟨legal,tail⟩ := List.forall_mem_cons.mp ok
    have next : ∃ y, Step limits h t y := by
      cases t with
      | lit x => exact ⟨[x],rfl⟩
      | copy d n =>
        obtain ⟨low,bounded,rfl⟩ := legal
        exact ⟨scalar h d 3,⟨by change d ≤ 32768;omega,by decide,by decide,by decide⟩,
          scalar_length ..,scalar_spec low (by omega)⟩
    obtain ⟨y,step⟩ := next
    obtain ⟨x,suffix⟩ := ih tail (h := h++y) (by rw [List.length_append];omega)
    exact ⟨_,.cons step suffix⟩

end RCompress.Deflate.Screen.Residual
