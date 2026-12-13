import RCompress.Spec.RecentReach
import RCompress.Reference.Scalar

namespace RCompress.Brotli.Encode.Cache
open LZ

def witness : List Token :=
  (List.replicate 4 (.lit 65)) ++ ([4,6,6,6,8,8,8,8].map (fun d => Token.copy d 2))

def path := phrases witness

theorem legal_path : Meaning (limits 16 2) [] path (List.replicate 20 65) := by
  apply converted
  exact LZ.decode_iff.mp (by decide +kernel)

theorem all_views : (possible {} path).Nodup ∧
    ∀ i : Slot, view (endpoint {} path) i ∈ endings {} path := by
  constructor
  · decide +kernel
  · have found : ∀ i : Fin 8, (endings {} path).any
        (fun a => decide (a = view (endpoint {} path) i)) = true := by decide +kernel
    intro i
    obtain ⟨a,m,eq⟩ := List.any_eq_true.mp (found i)
    rwa [← of_decide_eq_true eq]

theorem sharp (mode : Config) :
    (possible {} path).length = 8 ∧ (possible {} path).Nodup ∧
    ∀ t ∈ possible {} path, ∃ qs, Schedule mode.params {} path qs t := by
  refine ⟨width ..,all_views.1,?_⟩
  intro t seen
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
  exact (reachable (w := 16) ⟨by decide,by decide⟩ (eligible legal_path (by decide))).mp (all_views.2 i)

theorem lower (mode : Config) (states : List Recent)
    (complete : ∀ qs t, Schedule mode.params {} path qs t → t ∈ states) : 8 ≤ states.length := by
  rw [← (sharp mode).1]
  apply all_views.1.length_le_of_subset
  intro t hit
  obtain ⟨qs,yes⟩ := (sharp mode).2.2 _ hit
  exact complete _ _ yes

end RCompress.Brotli.Encode.Cache
