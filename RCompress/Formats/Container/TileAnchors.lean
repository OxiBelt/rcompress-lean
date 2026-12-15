import RCompress.Formats.Container.TileLookup

namespace RCompress.Container.Tiles.Aggregate.Anchors

def targets := List.range' 4 100

theorem target (j : Nat) : j ∈ targets ↔ 4 ≤ j ∧ j ≤ 103 := by
  rw [targets,List.mem_range']
  constructor
  · rintro ⟨i,le,eq⟩;omega
  · intro h;exact ⟨j-4,by omega,by omega⟩

def examples := (List.range' 2 63).flatMap fun k => [2^k,Predict.edge k]

set_option maxRecDepth 8192 in
theorem exhaustive :
    targets ⊆ examples.map Predict.start ∧
    examples.all (fun i => 4 ≤ i && i < 36451839895095363876) = true := by
  decide +kernel

def Asked (j : Nat) :=
  ∃ i, 4 ≤ i ∧ i < 36451839895095363876 ∧ Predict.start i = j

theorem reachable (j : Nat) : j ∈ targets ↔ Asked j := by
  constructor
  · intro mem
    obtain ⟨i,seen,eq⟩ := List.mem_map.mp (exhaustive.1 mem)
    have good := List.all_eq_true.mp exhaustive.2 i seen
    simp only [Bool.and_eq_true,decide_eq_true_eq] at good
    exact ⟨i,good.1,good.2,eq⟩
  · rintro ⟨i,big,small,rfl⟩
    obtain ⟨_,_,hi⟩ := Predict.close big (by omega)
    have min : 2 ≤ i.log2 := Nat.le_of_not_gt (by
      intro lt
      have := (Nat.log2_lt (show i ≠ 0 by omega)).mp lt
      omega)
    have ge : 4 ≤ Predict.baseAt i.log2 := by
      rw [Predict.baseAt,Nat.shiftRight_eq_div_pow];split <;> omega
    rw [target]
    refine ⟨?_,hi⟩
    simp only [Predict.start,Predict.lower]
    split <;> omega

def breadth (b f : Nat) := b+f+1

def Covers (b f : Nat) (anchors : List Nat) :=
  ∀ j ∈ targets, ∃ a ∈ anchors, a ≤ j+b ∧ j ≤ a+f

def area (b f a : Nat) := List.range' (a-b) (breadth b f)

theorem necessity {b f : Nat} {as : List Nat} (ok : Covers b f as) :
    100 ≤ as.length * breadth b f := by
  have sub : targets ⊆ as.flatMap (area b f) := by
    intro j mem
    obtain ⟨a,seen,low,hi⟩ := ok _ mem
    refine List.mem_flatMap.mpr ⟨a,seen,List.mem_range'.mpr ?_⟩
    unfold breadth
    exact ⟨j-(a-b),by omega,by omega⟩
  have many := (List.nodup_range' (s := 4) (n := 100)).length_le_of_subset sub
  simpa [List.length_flatMap,area,List.map_const'] using many

end RCompress.Container.Tiles.Aggregate.Anchors

namespace RCompress.Container.Tiles.Aggregate.Anchors

def slots (b f : Nat) := 99 / breadth b f + 1
def address (b f k : Nat) := min 103 (4+k*breadth b f+b)
def entry (b f j : Nat) := (j-4)/breadth b f
def table (b f : Nat) := (List.range (slots b f)).map (address b f)

theorem width (b f : Nat) : 0 < breadth b f := Nat.succ_pos _

theorem optimal {b f : Nat} {as : List Nat} (ok : Covers b f as) :
    slots b f ≤ as.length :=
  (Nat.div_lt_iff_lt_mul (width b f)).mpr (by have := necessity ok;omega)

theorem index (b f : Nat) {j : Nat} (ok : j ∈ targets) : entry b f j < slots b f := by
  obtain ⟨_,limit⟩ := (target j).mp ok
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

theorem inside (b f k : Nat) : address b f k ∈ targets := by
  rw [target,address];omega

theorem range (b f : Nat) {j : Nat} (ok : j ∈ targets) :
    let a := address b f (entry b f j)
    a ≤ j+b ∧ j ≤ a+f := by
  obtain ⟨lo,hi⟩ := (target j).mp ok
  have l := Nat.div_mul_le_self (j-4) (breadth b f)
  have h := Nat.lt_div_mul_add (a := j-4) (width b f)
  simp only [address,entry,breadth] at l h ⊢
  omega

theorem covers (b f : Nat) : Covers b f (table b f) := by
  intro j mem
  refine ⟨_,List.mem_map.mpr ⟨entry b f j,List.mem_range.mpr (index b f mem),rfl⟩,?_⟩
  exact range b f mem

theorem count (b f : Nat) : (table b f).length = slots b f := by
  simp [table]

theorem minimum (b f k : Nat) :
    (∃ as : List Nat, as.length ≤ k ∧ Covers b f as) ↔ slots b f ≤ k := by
  constructor
  · rintro ⟨as,le,ok⟩;exact Nat.le_trans (optimal ok) le
  · intro le;exact ⟨_,(count b f).symm ▸ le,covers b f⟩

end RCompress.Container.Tiles.Aggregate.Anchors

namespace RCompress.Container.Tiles.Aggregate.Anchors

structure Tariff where
  backward : Nat
  forward : Nat
  posB : 0 < backward
  posF : 0 < forward

def delay (p : Tariff) (a j : Nat) :=
  (a-j)*p.backward + (j-a)*p.forward

def feasible (p : Tariff) (budget time : Nat) :=
  ∃ as : List Nat, as.length ≤ budget ∧
    ∀ j, Asked j → ∃ a ∈ as, delay p a j ≤ time

def fee (p : Tariff) (time : Nat) :=
  slots (time/p.backward) (time/p.forward)

theorem service (p : Tariff) (a j t : Nat) :
    delay p a j ≤ t ↔ a ≤ j+t/p.backward ∧ j ≤ a+t/p.forward := by
  have back := Nat.le_div_iff_mul_le (x := a-j) (y := t) p.posB
  have next := Nat.le_div_iff_mul_le (x := j-a) (y := t) p.posF
  unfold delay
  by_cases le : a ≤ j
  · rw [Nat.sub_eq_zero_of_le le,Nat.zero_mul,Nat.zero_add,← next]
    exact ⟨fun h => ⟨Nat.le_trans le (Nat.le_add_right ..),by omega⟩,fun h => by omega⟩
  · rw [Nat.sub_eq_zero_of_le (by omega : j ≤ a),Nat.zero_mul,Nat.add_zero,← back]
    exact ⟨fun h => ⟨by omega,Nat.le_trans (by omega : j ≤ a) (Nat.le_add_right ..)⟩,
      fun h => by omega⟩

theorem characterize (p : Tariff) (budget time : Nat) :
    feasible p budget time ↔ fee p time ≤ budget := by
  simp only [feasible,← reachable,service]
  exact minimum _ _ _

def Efficient (p : Tariff) (k t : Nat) :=
  feasible p k t ∧ ∀ k' t', k' ≤ k → t' ≤ t → feasible p k' t' → k' = k ∧ t' = t

theorem weaken {p : Tariff} {k t u : Nat} (ok : feasible p k t) (more : t ≤ u) :
    feasible p k u := by
  obtain ⟨as,le,covers⟩ := ok
  refine ⟨as,le,?_⟩
  intro j h
  obtain ⟨a,hit,bound⟩ := covers j h
  exact ⟨a,hit,Nat.le_trans bound more⟩

theorem frontier (p : Tariff) (k t : Nat) :
    Efficient p k t ↔ k = fee p t ∧ (t = 0 ∨ k < fee p (t-1)) := by
  constructor
  · rintro ⟨ok,all⟩
    have le := (characterize ..).mp ok
    have eq := (all _ _ le (Nat.le_refl t) ((characterize ..).mpr (Nat.le_refl _))).1
    refine ⟨eq.symm,?_⟩
    by_cases z : t = 0
    · exact .inl z
    right
    apply Nat.lt_of_not_ge
    intro bad
    have := all k (t-1) (Nat.le_refl _) (by omega) ((characterize ..).mpr bad)
    omega
  · rintro ⟨rfl,sharp⟩
    refine ⟨(characterize ..).mpr (Nat.le_refl _),?_⟩
    intro n u le time ok
    have min := (characterize ..).mp (weaken ok time)
    have eq : u = t := by
      by_cases smaller : u < t
      · have hit := (characterize ..).mp (weaken ok (show u ≤ t-1 by omega))
        omega
      · omega
    exact ⟨Nat.le_antisymm le min,eq⟩

end RCompress.Container.Tiles.Aggregate.Anchors
