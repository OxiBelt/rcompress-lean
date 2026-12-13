import RCompress.Cost.HistoryPeak

namespace RCompress.Brotli.Encode.Cache

/-- Observation by a single real two-byte copy with its explicit tag. -/
def Reads (mode : Config) (r : Recent) (code d : Nat) :=
  ∃ t, Spells mode.params r (.back [] d 2) ⟨[],2,false,some ⟨code,0⟩⟩ t

def Nonzero (r : Recent) := ∀ i, i < 4 → 0 < r.short i

theorem observe (mode : Config) (r : Recent) {i d : Nat} (tag : i < 4) (pos : 0 < d) :
    Reads mode r i d ↔ r.short i = d := by
  constructor
  · rintro ⟨_,route⟩
    cases route with
    | back _ good => exact (Index.short good (by dsimp only;omega)).2.2
  · intro equal
    have valid : Index.Valid ⟨i,0⟩ mode.params r d :=
      ⟨⟨by change i < mode.params.alphabet;have := extent mode;omega,.inl rfl⟩,
        Nat.two_pow_pos _,by simp [Distances.resolve,show i < 16 by omega,equal],pos⟩
    have cmd : Command.Valid ⟨0,2,false⟩ := by simp [Command.Valid]
    exact ⟨_,.back cmd valid (by simp)⟩

theorem inject {r t : Recent} (mode : Config) (positive : Nonzero r)
    (same : ∀ i d, i < 4 → Reads mode r i d → Reads mode t i d) : r = t := by
  have diff (i : Nat) (le : i < 4) : t.short i = r.short i :=
    (observe mode t le (positive i le)).mp
      (same i _ le ((observe mode r le (positive i le)).mpr rfl))
  have a : t.last = r.last := diff 0 (by decide)
  have b : t.second = r.second := diff 1 (by decide)
  have c : t.third = r.third := diff 2 (by decide)
  have d : t.fourth = r.fourth := diff 3 (by decide)
  cases r;cases t;simp_all

theorem positive_views (r : Recent) (hit : r ∈ possible {} path) : Nonzero r := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
  have valid : ∀ a : Fin 8, ∀ b : Fin 4, 0 < (view (endpoint {} path) a).short b.val :=
    by decide +kernel
  exact fun j under => valid i ⟨j,under⟩

/-- A summary answering all explicit continuation queries must
    separate the eight histories at this one fixed input boundary. -/
theorem minimal {σ : Type} (mode : Config) (summarize : Recent → σ)
    (canRead : σ → Nat → Nat → Prop)
    (correct : ∀ qs t, Schedule mode.params {} path qs t →
      ∀ i d, i < 4 → (canRead (summarize t) i d ↔ Reads mode t i d)) :
    ((possible {} path).map summarize).Nodup ∧ ((possible {} path).map summarize).length = 8 := by
  have exact (r) (m : r ∈ possible {} path) :=
    (sharp mode).2.2 r m
  refine ⟨?_,by rw [List.length_map,width]⟩
  rw [List.Nodup,List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ all_views.1
  intro a b ha hb different eq
  obtain ⟨qa,first⟩ := exact a ha
  obtain ⟨qb,second⟩ := exact b hb
  refine different (inject mode (positive_views a ha) ?_)
  intro i d low reads
  apply (correct _ _ second i d low).mp
  rw [← eq]
  exact (correct _ _ first i d low).mpr reads

end RCompress.Brotli.Encode.Cache
