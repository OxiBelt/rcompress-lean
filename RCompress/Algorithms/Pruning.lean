import RCompress.Algorithms.Records

namespace RCompress.LZ

/-- A local change must preserve emitted length, so the suffix observes
    exactly the same history and remaining input. This is sufficient for
    pure selectors with additive/maximal bills. -/
structure Pruning (cost : Token → Cost) (small large : Selector) : Prop where
  sub : ∀ h s t, t ∈ small h s → t ∈ large h s
  cover : ∀ h s t, t ∈ large h s →
    ∃ u ∈ small h s, u.size = t.size ∧ (cost u).NoWorse (cost t)

variable {p : Limits} {w : Nat} {g f : Selector} {charge : Token → Cost}
  {ts : List Token} {h s : Bytes}

theorem Pruning.path (ok : Pruning charge g f) (path : Path f h s ts) :
    ∃ us, Path g h s us ∧ us.length = ts.length ∧
      (bill charge us).NoWorse (bill charge ts) := by
  induction ts generalizing h s with
  | nil => exact ⟨[], path, rfl, .refl _⟩
  | cons t ts ih =>
    obtain ⟨u, hu, eq, le⟩ := ok.cover _ _ _ path.1
    obtain ⟨us, rest, len, cost⟩ := ih path.2
    refine ⟨u :: us, ⟨hu, ?_⟩, by simp [len], le.seq cost⟩
    rwa [eq]

def candidates (g : Selector) (h s : Bytes) (charge : Token → Cost) :=
  (paths g h s s.length).map (bill charge)

theorem Pruning.frontier (ok : Pruning charge g f) (h s : Bytes) (c : Cost) :
    c ∈ RCompress.frontier (candidates g h s charge) ↔
      c ∈ RCompress.frontier (candidates f h s charge) := by
  rw [mem_frontier, mem_frontier]
  apply Cost.frontier_eq
  · intro x mem
    obtain ⟨ts, run, rfl⟩ := List.mem_map.mp mem
    obtain ⟨path, len⟩ := mem_paths.mp run
    exact List.mem_map.mpr ⟨_, mem_paths.mpr ⟨path.mono ok.sub, len⟩, rfl⟩
  · intro x mem
    obtain ⟨ts, run, rfl⟩ := List.mem_map.mp mem
    obtain ⟨path, len⟩ := mem_paths.mp run
    obtain ⟨us, valid, eq, le⟩ := ok.path path
    exact ⟨_, List.mem_map.mpr ⟨us, mem_paths.mpr ⟨valid, eq ▸ len⟩, rfl⟩, le⟩

def directCharge (price : Token → Nat) (w : Nat) (t : Token) : Cost :=
  match t with
  | .lit _ => ⟨price t, 1, 0⟩
  | .copy d n => ⟨price t, waves w n d, d⟩

/-- A precondition on standalone token prices. Frequency-dependent or
    parse-state-dependent costs require a separate argument. -/
def OrderedPrice (p : Limits) (price : Token → Nat) : Prop :=
  ∀ d e n, 0 < d → d ≤ e → Range p e n → price (.copy d n) ≤ price (.copy e n)

theorem reduced_sub (p : Limits) (w : Nat) (h s : Bytes) (t : Token)
    (mem : t ∈ reduced p w h s) : t ∈ full p h s := by
  cases t with
  | lit _ => exact lit_edge.mpr (lit_edge.mp mem)
  | copy _ _ =>
    obtain ⟨len, keep⟩ := copy_edge.mp mem
    exact copy_edge.mpr ⟨len, (record_mem keep).1⟩

theorem thin_pruning {price : Token → Nat} (ordered : OrderedPrice p price) (w : Nat) :
    Pruning (directCharge price w) (reduced p w) (full p) := by
  refine ⟨reduced_sub p w, ?_⟩
  intro h s t mem
  cases t with
  | lit b => exact ⟨.lit b, lit_edge.mpr (lit_edge.mp mem), rfl, .refl _⟩
  | copy d n =>
    obtain ⟨hn, hd⟩ := copy_edge.mp mem
    obtain ⟨e, keep, le, cheaper⟩ := thin_cover (distance_order p h s n) hd w n
    have he := mem_distances.mp (record_mem keep).1
    exact ⟨.copy e n, copy_edge.mpr ⟨hn, keep⟩, rfl,
      ordered e d n he.2.2.1 le (mem_distances.mp hd).1, cheaper, le⟩

theorem reduced_exact {price : Token → Nat} (ordered : OrderedPrice p price) (w : Nat)
    (h s : Bytes) (c : Cost) :
    c ∈ frontier (candidates (reduced p w) h s (directCharge price w)) ↔
    Cost.Efficient (Attainable p h s (bill (directCharge price w))) c :=
  ((thin_pruning ordered w).frontier h s c).trans oracle_exact

end RCompress.LZ
