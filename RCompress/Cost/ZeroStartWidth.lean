import RCompress.Spec.StartRepresentative

namespace RCompress.Deflate.Describe.Obligation
open PrefixCode RCompress.Deflate.Dynamic

def projected (m : Metadata) := (indices (prices m)).map (prices m)

variable {m : Metadata} {i : Nat}

theorem image (m : Metadata) (s : Nat) (h : s ∈ indices (prices m)) :
    s < (scatter m.fields).length := by
  simpa [scatter] using small _ _ h

theorem fits (m : Metadata) : Fits (projected m) 7 := by
  have bound : ∀ d ∈ projected m, d ≤ 7 := by
    intro d hit
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hit
    apply m.safe.2
    exact List.mem_of_getElem? (i := s)
      (by rw [prices,width,List.getElem?_eq_getElem (image _ _ mem)];rfl)
  refine ⟨?_,bound⟩
  rw [← mass_sum bound,projected,List.map_map]
  exact portion m.safe (unique _) (image _)

theorem value (m : Metadata) (small : i < 16) :
    width (projected m) i = reduce (prices m) i := by
  simp [width,projected,indices,List.getElem?_range small,reduce]

theorem rate_min {xs : List Nat}
    (cap : ∀ w ∈ xs, w < 16 ∧ 0 < reduce (prices m) w) :
    minimum xs ≤ paid (reduce (prices m)) xs := by
  have lower := PrefixCode.optimal (n := 16) (by decide : 0 < 7) (by decide)
    (fun w h => (cap w h).1) (fits m) (fun w h => by rw [value m (cap w h).1];exact (cap w h).2)
  have eq : xs.map (width (projected m)) = xs.map (reduce (prices m)) :=
    List.map_congr_left fun w h => value m (cap w h).1
  unfold bill at lower
  rw [eq] at lower
  exact lower

end RCompress.Deflate.Describe.Obligation
