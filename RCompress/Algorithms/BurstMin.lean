import RCompress.Algorithms.BurstMatrix

namespace RCompress.Brotli.Encode.Optimal.Burst
open Cache

structure Minimal (m : Config) (p : Rates) (b : Toll) (ss : List Item) (x : Column) : Prop where
  sound : ∀ {t y}, x.atCount t = some y → Route m p b ss y.actions t y.amount
  cover : ∀ {as t k}, Route m p b ss as t k → ∃ y, x.atCount t = some y ∧ y.amount ≤ k

variable {m : Config} {p : Rates} {b : Toll} {s : Item} {ss : List Item}
  {x : Column} {a : Act} {t u : Count} {y : Line} {k : Nat} {as : List Act}

theorem initial (m : Config) (p : Rates) (b : Toll) : Minimal m p b [] constant := by
  constructor
  · intro t y hit
    cases t <;> cases hit
    exact .nil
  · intro as t k path;cases path
    exact ⟨_,rfl,Nat.le_refl _⟩

theorem soundAlt (ok : Minimal m p b ss x)
    (mem : y ∈ alternatives (bids m p s) b x t) :
    Route m p b (s::ss) y.actions t y.amount := by
  obtain ⟨⟨flag,w⟩,inside,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨bid,head,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨z,tail,rest⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨e,over,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨live,posted,on⟩ := soundBid head
  dsimp only at on tail over
  rw [← on] at inside
  rw [← follows.mp inside]
  exact .cons live posted over (ok.sound tail)

theorem bestAlt (ok : Minimal m p b ss x) (path : Route m p b (s::ss) as t k) :
    ∃ y ∈ alternatives (bids m p s) b x t, y.amount ≤ k := by
  cases path with
  | @cons _ a _ _ t h n e hit posted fee later =>
    obtain ⟨o,found,cheap⟩ := bestBid hit posted
    obtain ⟨z,ran,le⟩ := ok.cover later
    have same := (soundBid found).2.2
    have extra : o.act.over b t = some e := (over_eq same).trans fee
    refine ⟨⟨o.amount+e+z.amount,o.act::z.actions⟩,
      List.mem_filterMap.mpr ⟨_,follows.mpr rfl,?_⟩,?_⟩
    · simp [takeStep,found,ran,extra]
    · dsimp;omega

theorem advanceMin (ok : Minimal m p b ss x) (s : Item) :
    Minimal m p b (s::ss) (advance m p b x s) := by
  constructor
  · intro t y got
    rw [advance,entry] at got
    exact soundAlt ok (List.minOn?_mem got)
  · intro as t k path
    obtain ⟨_,mem,le⟩ := bestAlt ok path
    rw [advance,entry]
    exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem),
      Nat.le_trans (List.apply_minOn_le_of_mem mem) le⟩

theorem optimal (m : Config) (p : Rates) (b : Toll) (ss : List Item) :
    Minimal m p b ss (collect m p b ss) := by
  induction ss with
  | nil => exact initial ..
  | cons s ss ih =>
    rw [collect,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact advanceMin ih _

end RCompress.Brotli.Encode.Optimal.Burst
