import RCompress.Algorithms.OffsetWire

/-! When exactly one label survives and a new request admits no
    repeat encoding, one direct extension can replace expansion,
    grouping and selection. Repeated equal slots in the envelope
    need special care for equality of the actual label lists. -/
namespace RCompress.Zstd.DP

def Forced (r : Repeats) (q : Request) :=
  0 < q.distance ∧ q.distance ≠ r.second ∧ q.distance ≠ r.third ∧
    (if q.literals = 0 then q.distance+1 ≠ r.first else q.distance ≠ r.first)

instance (r : Repeats) (q : Request) : Decidable (Forced r q) := by
  unfold Forced
  infer_instance

variable {r : Repeats} {q : Request}

def direct (r : Repeats) (q : Request) : Repeats := ⟨q.distance,r.first,r.second⟩

theorem unique (ok : Forced r q) :
    aliases r q.literals q.distance = [(q.distance+3,direct r q)] := by
  obtain ⟨pos,b,c,last⟩ := ok
  have beyond : 3 < q.distance+3 := by omega
  by_cases zero : q.literals = 0
  · rw [ite_eq_left zero] at last
    by_cases one : r.first > 1
    · have no : r.first-1 ≠ q.distance := by omega
      simp [aliases,resolve,zero,beyond,one,Ne.symm b,Ne.symm c,no,direct]
    · simp [aliases,resolve,zero,beyond,one,Ne.symm b,Ne.symm c,direct]
  · rw [ite_eq_right zero] at last
    simp [aliases,resolve,zero,beyond,Ne.symm b,Ne.symm c,Ne.symm last,direct]

theorem iff_unique (pos : 0 < q.distance) :
    Forced r q ↔ aliases r q.literals q.distance = [(q.distance+3,direct r q)] := by
  refine ⟨unique,fun only => ?_⟩
  have other (v : Nat) (s : Repeats) (lo : v ≤ 3)
      (tr : Transition r q.literals v s) (eq : s.first = q.distance) : False := by
    have mem := alias_iff.mpr ⟨tr,eq⟩
    rw [only,List.mem_singleton,Prod.mk.injEq] at mem
    omega
  by_cases zero : q.literals = 0
  · rw [Forced,ite_eq_left zero]
    refine ⟨pos,fun h => other 1 ⟨r.second,r.first,r.third⟩ (by decide)
        (.inr (.inr (.inl ⟨.inr ⟨zero,rfl⟩,rfl⟩))) h.symm,
      fun h => other 2 ⟨r.third,r.first,r.second⟩ (by decide)
        (.inr (.inr (.inr (.inl ⟨.inr ⟨zero,rfl⟩,rfl⟩)))) h.symm,?_⟩
    intro h
    exact other 3 ⟨r.first-1,r.first,r.second⟩ (by decide)
      (.inr (.inr (.inr (.inr ⟨zero,rfl,by omega,rfl⟩)))) (show r.first-1 = q.distance by omega)
  · have positive := Nat.pos_of_ne_zero zero
    rw [Forced,ite_eq_right zero]
    exact ⟨pos,fun h => other 2 ⟨r.second,r.first,r.third⟩ (by decide)
        (.inr (.inr (.inl ⟨.inl ⟨positive,rfl⟩,rfl⟩))) h.symm,
      fun h => other 3 ⟨r.third,r.first,r.second⟩ (by decide)
        (.inr (.inr (.inr (.inl ⟨.inl ⟨positive,rfl⟩,rfl⟩)))) h.symm,
      fun h => other 1 r (by decide) (.inr (.inl ⟨positive,rfl,rfl⟩)) h.symm⟩


def Distinct (r : Repeats) :=
  r.first ≠ r.second ∧ r.first ≠ r.third ∧ r.second ≠ r.third

instance (r : Repeats) : Decidable (Distinct r) := by
  unfold Distinct
  infer_instance

theorem nodup (ok : Distinct r) : (envelope r).Nodup := by
  cases r
  simp [envelope,Distinct] at *
  grind

theorem single_choice (x : Label) (states : List Repeats)
    (distinct : states.Nodup) (here : x.state ∈ states) :
    states.filterMap (select [x]) = [x] := by
  have sel (y : Repeats) : select [x] y = if x.state = y then some x else none := by
    by_cases same : x.state = y
    · simp [select,same]
    · simp [select,same]
  induction states with
  | nil => contradiction
  | cons s ss ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp distinct
    rw [List.filterMap_cons,sel]
    rcases List.mem_cons.mp here with same | rest
    · rw [ite_eq_left same]
      simp only [List.cons.injEq,true_and]
      apply List.filterMap_eq_nil_iff.mpr
      intro t mem
      rw [sel,ite_eq_right (by intro e;rw [← e,same] at mem;contradiction)]
    · rw [ite_eq_right (by intro e;rw [e] at rest;contradiction)]
      exact ih tail rest

def immediate (price : Nat → Nat) (x : Label) (q : Request) :=
  extend price x (q.distance+3) (direct x.state q)

theorem bypass (price : Nat → Nat) (base : Repeats) (x : Label) (q : Request)
    (within : x.state ∈ envelope base) (only : Forced x.state q)
    (ok : Distinct (move base q.distance)) :
    advance price ⟨base,[x]⟩ q = ⟨move base q.distance,[immediate price x q]⟩ := by
  have legal := (alias_iff.mp (raw_alias x.state q.literals only.1)).1
  have present : (immediate price x q).state ∈ envelope (move base q.distance) :=
    envelope_step within legal
  simp only [advance,expand,List.flatMap_cons,List.flatMap_nil,unique only,
    List.map_cons,List.map_nil,List.append_nil]
  exact congrArg (Row.mk _) (single_choice (immediate price x q) _ (nodup ok) present)

/-- A forced extension can be requested by several identical slots.
    Compute its multiplicity without enumerating the slots. -/
def copies (base target : Repeats) :=
  if base.first = base.second then
    if target.third = base.first then
      if base.third = base.first then 5 else 4
    else 1
  else if target.second = base.second ∧ target.third = base.third ∧
      (base.third = base.first ∨ base.third = base.second) then 2
    else 1

theorem copies_exact (b s : Repeats) (mem : s ∈ envelope b) :
    copies b s = (envelope b).count s := by
  obtain ⟨a,b,c⟩ := b
  simp only [envelope,List.mem_cons,List.not_mem_nil,or_false] at mem
  by_cases ab : a = b
  · subst b
    by_cases ac : a = c
    · subst c;rcases mem with rfl | rfl | rfl | rfl | rfl <;>
        simp [copies,envelope]
    · rcases mem with rfl | rfl | rfl | rfl | rfl <;>
        simp [copies,envelope,ac,Ne.symm ac]
  · by_cases ac : a = c
    · subst c;rcases mem with rfl | rfl | rfl | rfl | rfl <;>
        simp [copies,envelope,ab,Ne.symm ab]
    · by_cases bc : b = c
      · subst c;rcases mem with rfl | rfl | rfl | rfl | rfl <;>
          simp [copies,envelope,ab,Ne.symm ab]
      · rcases mem with rfl | rfl | rfl | rfl | rfl <;>
          simp [copies,envelope,ab,Ne.symm ab,ac,Ne.symm ac,bc,Ne.symm bc]

theorem one_candidate (x : Label) (states : List Repeats) :
    states.filterMap (select [x]) = List.replicate (states.count x.state) x := by
  induction states with
  | nil => rfl
  | cons s ss ih =>
    rw [List.filterMap_cons,List.count_cons,ih]
    by_cases eq : x.state = s
    · subst s;simp [select,List.replicate_succ]
    · simp [select,eq,Ne.symm eq]

def jump (price : Nat → Nat) (base : Repeats) (x : Label) (q : Request) : Row :=
  let b := move base q.distance
  let next := immediate price x q
  ⟨b,List.replicate (copies b next.state) next⟩

theorem jump_eq (price : Nat → Nat) (base : Repeats) (x : Label) (q : Request)
    (within : x.state ∈ envelope base) (only : Forced x.state q) :
    jump price base x q = advance price ⟨base,[x]⟩ q := by
  have legal := (alias_iff.mp (raw_alias x.state q.literals only.1)).1
  have present : (immediate price x q).state ∈ envelope (move base q.distance) :=
    envelope_step within legal
  simp only [jump,copies_exact _ _ present,advance,expand,List.flatMap_cons,List.flatMap_nil,
    unique only,List.map_cons,List.map_nil,List.append_nil,one_candidate]
  rfl

theorem duplicate_target :
    let q : Request := ⟨1,2⟩
    let b : Repeats := ⟨1,1,1⟩
    Forced b q ∧ (advance Nat.log2 (start b) q).labels.length = 2 := by decide +kernel

end RCompress.Zstd.DP
