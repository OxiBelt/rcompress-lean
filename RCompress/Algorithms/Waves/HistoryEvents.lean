import RCompress.Algorithms.Waves.CeilingIntervals

namespace RCompress.LZ.Wave.Rebase.Bounds

def walk (w stop : Nat) (ts : List Token) (start : Nat) : List Nat :=
  if start < stop then
    start :: walk w stop ts (max (start+1) (band w start stop ts).2)
  else []
termination_by stop-start
decreasing_by omega

def keys (w hi : Nat) (ts : List Token) := walk w (hi+1) ts (required ts)

variable {w hi stop c y : Nat} {ts : List Token} {p : Limits} {h out : Bytes}

theorem next (valid : Expands p h ts out) (room : required ts ≤ c)
    (lt : c < stop) (live : (band w c stop ts).2 < stop) :
    let u := (band w c stop ts).2
    (band w u stop ts).1 = u := by
  let u := (band w c stop ts).2
  have ⟨_,l,hit,_⟩ := safe (w := w) valid room lt
  have gap : c < u := hit
  have reach : required ts ≤ u := by omega
  have ⟨ok,le,top,_⟩ := safe (w := w) valid reach live
  refine Nat.le_antisymm le (Nat.le_of_not_lt ?_)
  intro short
  have bad : signature w c ts ≠ signature w u ts := by
    intro eq
    exact (Nat.lt_irrefl u) (((exact valid room reach live).mp eq).2)
  by_cases atC : (band w u stop ts).1 ≤ c
  · exact bad ((exact valid reach room lt).mpr ⟨atC,Nat.lt_trans gap top⟩).symm
  · have earlier : (band w u stop ts).1 < u := short
    have h₁ := (exact (w := w) valid room ok (Nat.lt_trans earlier live)).mpr
      ⟨Nat.le_trans l (Nat.le_of_not_ge atC),earlier⟩
    exact bad (h₁.trans (key valid reach live).symm)

theorem inside {start : Nat} (hit : c ∈ walk w stop ts start) :
    start ≤ c ∧ c < stop := by
  rw [walk] at hit
  split at hit
  next =>
    rcases List.mem_cons.mp hit with eq|tail
    · omega
    · have ⟨l,u⟩ := inside tail
      omega
  next => contradiction
termination_by stop-start
decreasing_by omega

theorem sorted (w stop : Nat) (ts : List Token) (start : Nat) :
    (walk w stop ts start).Pairwise (· < ·) := by
  rw [walk]
  split
  next =>
    rw [List.pairwise_cons]
    exact ⟨fun _ hit => Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (Nat.le_max_left ..)) (inside hit).1,
      sorted _ _ _ _⟩
  next => exact .nil
termination_by stop-start
decreasing_by omega

theorem selected {start : Nat} (valid : Expands p h ts out)
    (room : required ts ≤ start) (align : start < stop → (band w start stop ts).1 = start)
    (hit : c ∈ walk w stop ts start) : (band w c stop ts).1 = c := by
  rw [walk] at hit
  split at hit
  next lt =>
    rcases List.mem_cons.mp hit with eq|tail
    · exact eq.symm ▸ align lt
    · have ⟨_,_,top,_⟩ := safe (w := w) valid room lt
      rw [Nat.max_eq_right top] at tail
      exact selected valid (Nat.le_trans room (Nat.le_of_lt top)) (next valid room lt) tail
  next => contradiction
termination_by stop-start
decreasing_by omega

end RCompress.LZ.Wave.Rebase.Bounds

namespace RCompress.LZ.Wave.Rebase.Bounds

variable {w hi stop c : Nat} {ts : List Token} {p : Limits} {h out : Bytes}

theorem included {start : Nat} (valid : Expands p h ts out)
    (room : required ts ≤ start) (le : start ≤ c) (lt : c < stop)
    (align : (band w c stop ts).1 = c) : c ∈ walk w stop ts start := by
  have ok : start < stop := Nat.lt_of_le_of_lt le lt
  rw [walk,ite_eq_left ok,List.mem_cons]
  by_cases eq : c = start
  · exact .inl eq
  right
  have ⟨_,left,top,_⟩ := safe (w := w) valid room ok
  rw [Nat.max_eq_right top]
  have bound : (band w start stop ts).2 ≤ c := by
    apply Nat.le_of_not_gt
    intro tooHigh
    have r := Nat.le_trans room le
    have same := (exact valid room r lt).mpr ⟨Nat.le_trans left le,tooHigh⟩
    have reverse := ((exact valid r room ok).mp same.symm).1
    omega
  exact included valid (Nat.le_trans room (Nat.le_of_lt top)) bound lt align
termination_by stop-start
decreasing_by omega

theorem keys_iff (valid : Expands p h ts out) :
    c ∈ keys w hi ts ↔
      required ts ≤ c ∧ c ≤ hi ∧ (band w c (hi+1) ts).1 = c := by
  constructor
  · intro hit
    have ⟨a,b⟩ := inside hit
    exact ⟨a,Nat.le_of_lt_succ b,selected valid (Nat.le_refl _) (fun h => by
      have ⟨l,u,_,_⟩ := safe (w := w) valid (Nat.le_refl _) h
      exact Nat.le_antisymm u l) hit⟩
  · rintro ⟨room,le,key⟩
    exact included valid (Nat.le_refl _) room (Nat.lt_succ_of_le le) key

theorem represents (valid : Expands p h ts out) (room : required ts ≤ c) (le : c ≤ hi) :
    ∃ x ∈ keys w hi ts, x ≤ c ∧ signature w c ts = signature w x ts := by
  have lt := Nat.lt_succ_of_le le
  have ⟨l,u,_,_⟩ := safe (w := w) valid room lt
  have eq := key (w := w) valid room lt
  refine ⟨_,(keys_iff valid).mpr ⟨l,Nat.le_trans u le,?_⟩,u,eq⟩
  have top := Nat.lt_of_le_of_lt u lt
  have ⟨_,low,_,_⟩ := safe (w := w) valid l top
  have hi' := Nat.lt_of_le_of_lt (Nat.le_trans low u) lt
  have eq' := eq.trans (key valid l top)
  exact Nat.le_antisymm low (((exact valid room (safe valid l top).1 hi').mp eq').1)

theorem demand_key (valid : Expands p h ts out) (hit : c ∈ keys w hi ts) :
    demand (Shortcut.program c ts) = c := by
  obtain ⟨l,u,eq⟩ := (keys_iff valid).mp hit
  have h := tight (w := w) valid l (Nat.lt_succ_of_le u)
  rwa [eq] at h

theorem distinct (valid : Expands p h ts out) {a b : Nat} (one : a ∈ keys w hi ts)
    (two : b ∈ keys w hi ts) (eq : signature w a ts = signature w b ts) : a = b := by
  obtain ⟨la,ua,ea⟩ := (keys_iff valid).mp one
  obtain ⟨lb,ub,eb⟩ := (keys_iff valid).mp two
  have ab := ((exact valid la lb (Nat.lt_succ_of_le ub)).mp eq).1
  have ba := ((exact valid lb la (Nat.lt_succ_of_le ua)).mp eq.symm).1
  exact Nat.le_antisymm (Nat.le_trans (Nat.le_of_eq ea.symm) ab)
    (Nat.le_trans (Nat.le_of_eq eb.symm) ba)

end RCompress.LZ.Wave.Rebase.Bounds
