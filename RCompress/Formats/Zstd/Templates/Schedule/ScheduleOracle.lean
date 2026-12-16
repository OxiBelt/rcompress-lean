import RCompress.Formats.Zstd.Templates.Schedule.WorkBound

namespace RCompress.Zstd.Templates.Schedule
open Huffman

/-- Enumerate every legal schedule recursively, including a
    non-winning action on an eligible but unprofitable block. -/
def costs (s : State) : List Job → List Nat
  | [] => [0]
  | j::js => (costs s js).map (j.plain+·) ++
    j.allowed.flatMap (fun a => (costs (some a) js).map (j.reuse+charge s a+·))

theorem oracle {s : State} {n : Nat} {js : List Job} :
    n ∈ costs s js ↔ ∃ log, Route s js log n := by
  induction js generalizing s n with
  | nil =>
    constructor
    · intro h
      have eq : n = 0 := List.mem_singleton.mp h
      exact ⟨_,eq.symm ▸ Route.nil s⟩
    · rintro ⟨_,h⟩
      cases h
      exact List.mem_cons_self
  | cons j js ih =>
    rw [costs,List.mem_append]
    constructor
    · rintro (keep|pick)
      · obtain ⟨k,hit,rfl⟩ := List.mem_map.mp keep
        obtain ⟨_,run⟩ := ih.mp hit
        exact ⟨_,.keep run⟩
      · obtain ⟨a,hit,more⟩ := List.mem_flatMap.mp pick
        obtain ⟨k,low,rfl⟩ := List.mem_map.mp more
        obtain ⟨_,run⟩ := ih.mp low
        exact ⟨_,.use hit run⟩
    · rintro ⟨_,path⟩
      cases path with
      | keep run => exact .inl (List.mem_map.mpr ⟨_,ih.mpr ⟨_,run⟩,rfl⟩)
      | use hit run =>
        exact .inr (List.mem_flatMap.mpr ⟨_,hit,List.mem_map.mpr ⟨_,ih.mpr ⟨_,run⟩,rfl⟩⟩)

theorem agrees (js : List Job) (s : State) :
    let cost := price (loop js).view s js
    cost ∈ costs s js ∧ ∀ n ∈ costs s js, cost ≤ n := by
  rw [(correct js).2.2]
  have answer := solvePrice s js
  refine ⟨oracle.mpr ⟨_,answer.1⟩,?_⟩
  intro n hit
  obtain ⟨_,run⟩ := oracle.mp hit
  exact answer.2 _ _ run

end RCompress.Zstd.Templates.Schedule
