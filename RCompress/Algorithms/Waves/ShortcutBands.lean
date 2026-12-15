import RCompress.Algorithms.Waves.PeriodicRemap

namespace RCompress.LZ.Wave.Shortcut.Bands

/-- An operand run, not a wire match. Its length need not meet
    the format minimum. -/
structure Run where
  distance : Nat
  count : Nat
  deriving Repr, DecidableEq, BEq

def expand (rs : List Run) :=
  rs.flatMap fun r => List.replicate r.count (Op.back r.distance)

def ramp (d q : Nat) := (List.range q).map fun i => Run.mk ((i+1)*d) d

def bands (cap d n : Nat) :=
  if n = 0 then [] else
    let q := periods cap d (n-1)
    ramp d q ++ [⟨(q+1)*d,n-q*d⟩]

variable {q d i n cap : Nat}

theorem ramp_step (d q : Nat) :
    ramp d (q+1) = ramp d q ++ [⟨(q+1)*d,d⟩] := by
  rw [ramp,List.range_succ,List.map_append];rfl

theorem concat (a b : List Run) : expand (a++b) = expand a ++ expand b := by
  rw [expand,List.flatMap_append];rfl

theorem one (d n : Nat) : expand [⟨d,n⟩] = List.replicate n (.back d) := by
  simp [expand]

theorem ramp_size (d q : Nat) : (expand (ramp d q)).length = q*d := by
  induction q with
  | zero => simp [ramp,expand]
  | succ q ih =>
    rw [ramp_step,concat,one,List.length_append,ih,List.length_replicate,Nat.succ_mul]

theorem read (pos : 0 < d) (lt : i < q*d) :
    (expand (ramp d q))[i]? = some (.back ((i/d+1)*d)) := by
  induction q with
  | zero => simp at lt
  | succ q ih =>
    rw [ramp_step,concat,one]
    by_cases early : i < q*d
    · rw [List.getElem?_append_left (by rw [ramp_size];exact early),ih early]
    · have eq : i/d = q := Nat.le_antisymm
        (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr lt))
        ((Nat.le_div_iff_mul_le pos).mpr (Nat.le_of_not_gt early))
      rw [List.getElem?_append_right (by rw [ramp_size];omega),ramp_size,
        List.getElem?_replicate_of_lt (by rw [Nat.succ_mul] at lt;omega),eq]

theorem bound (cap d i : Nat) : periods cap d i*d ≤ i :=
  Nat.le_trans (Nat.mul_le_mul_right d (Nat.min_le_right ..)) (Nat.div_mul_le_self ..)

theorem size (cap d n : Nat) : (expand (bands cap d n)).length = n := by
  rw [bands]
  split
  next eq => subst n;rfl
  next live =>
    dsimp only
    rw [concat,one,List.length_append,ramp_size,List.length_replicate]
    have := bound cap d (n-1)
    omega

end RCompress.LZ.Wave.Shortcut.Bands

namespace RCompress.LZ.Wave.Shortcut.Bands

variable {d cap i n : Nat}

theorem atIndex (pos : 0 < d) (hit : i < n) :
    (expand (bands cap d n))[i]? = some (.back (offset cap d i)) := by
  let q := periods cap d (n-1)
  have capQ : q ≤ cap/d-1 := Nat.min_le_left ..
  have earlier : i/d ≤ (n-1)/d := Nat.div_le_div_right (by omega)
  rw [bands,ite_eq_right (by omega : n ≠ 0)]
  dsimp only
  rw [concat,one,offset]
  by_cases early : i < q*d
  · have small := (Nat.div_lt_iff_lt_mul pos).mpr early
    rw [List.getElem?_append_left (by rw [ramp_size];exact early),read pos early,periods,
      Nat.min_eq_right (by omega)]
  · have le := (Nat.le_div_iff_mul_le pos).mpr (Nat.le_of_not_gt early)
    have eq : periods cap d i = q := by unfold periods;unfold q periods at *;omega
    rw [List.getElem?_append_right (by rw [ramp_size];exact Nat.le_of_not_gt early),ramp_size,
      List.getElem?_replicate_of_lt (show i-q*d < n-q*d by omega),eq]

theorem exact (pos : 0 < d) (cap n : Nat) : expand (bands cap d n) = copy cap d n := by
  apply List.ext_getElem?;intro i
  by_cases small : i < n
  · rw [atIndex pos small,copy,List.getElem?_map,List.getElem?_range small];rfl
  · rw [List.getElem?_eq_none (by rw [size];omega),List.getElem?_eq_none (by rw [copySize];omega)]

theorem count (cap d n : Nat) :
    (bands cap d n).length = if n = 0 then 0 else periods cap d (n-1)+1 := by
  simp [bands,ramp];split <;> simp

end RCompress.LZ.Wave.Shortcut.Bands

namespace RCompress.LZ.Wave.Shortcut.Bands

variable {d cap n : Nat}

theorem valid (pos : 0 < d) {r : Run} (hit : r ∈ bands cap d n) :
    0 < r.count ∧ d ≤ r.distance ∧ r.distance ≤ max cap d := by
  rw [bands] at hit
  split at hit
  next => contradiction
  next active =>
    have ⟨_,low,high,_⟩ := admissible pos cap (n-1)
    rw [offset] at low high
    have := bound cap d (n-1)
    rcases List.mem_append.mp hit with head|last
    · obtain ⟨i,mem,rfl⟩ := List.mem_map.mp head
      exact ⟨pos,Nat.le_mul_of_pos_left d (Nat.succ_pos _),
        Nat.le_trans (Nat.mul_le_mul_right d (Nat.succ_le_succ
          (Nat.le_of_lt (List.mem_range.mp mem)))) high⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨by dsimp only;omega,low,high⟩

theorem capped (pos : 0 < d) (room : d ≤ cap) (n : Nat) :
    (bands cap d n).length ≤ min n (cap/d) := by
  rw [count]
  split
  · exact Nat.zero_le _
  next =>
    have nle := Nat.div_le_self (n-1) d
    have live : 1 ≤ cap/d := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    unfold periods;omega

end RCompress.LZ.Wave.Shortcut.Bands

namespace RCompress.LZ.Wave.Shortcut.Bands

theorem distinct {d : Nat} (pos : 0 < d) (cap n : Nat) :
    ((bands cap d n).map Run.distance).Nodup := by
  rw [bands]
  split
  · exact List.Pairwise.nil
  next =>
    let q := periods cap d (n-1)
    have eq : (ramp d q ++ [Run.mk ((q+1)*d) (n-q*d)]).map Run.distance =
        (List.range (q+1)).map (fun i => (i+1)*d) := by
      rw [List.range_succ,List.map_append,List.map_append,ramp,List.map_map];rfl
    rw [eq]
    exact List.Pairwise.map _ (fun _ _ h same => h
      (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right pos same))) List.nodup_range

theorem minimal {cap d n : Nat} (pos : 0 < d) {rs : List Run}
    (same : expand rs = copy cap d n) : (bands cap d n).length ≤ rs.length := by
  have sub : (bands cap d n).map Run.distance ⊆ rs.map Run.distance := by
    intro a hit
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hit
    have here : Op.back r.distance ∈ expand (bands cap d n) :=
      List.mem_flatMap.mpr ⟨r,mem,List.mem_replicate.mpr
        ⟨Nat.ne_of_gt (valid pos mem).1,rfl⟩⟩
    rw [exact pos,← same] at here
    obtain ⟨s,inSet,occurs⟩ := List.mem_flatMap.mp here
    exact List.mem_map.mpr ⟨s,inSet,(Op.back.inj (List.mem_replicate.mp occurs).2).symm⟩
  have := (distinct pos cap n).length_le_of_subset sub
  rwa [List.length_map,List.length_map] at this

end RCompress.LZ.Wave.Shortcut.Bands
