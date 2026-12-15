import RCompress.Algorithms.Waves.AncestorShortcuts

namespace RCompress.LZ.Wave.Shortcut

/-- Number of extra whole periods that may be skipped at relative
    output position i. Preserve the original distance if cap < d. -/
def periods (cap d i : Nat) := min (cap/d-1) (i/d)
def offset (cap d i : Nat) := (periods cap d i+1)*d

def copy (cap d n : Nat) :=
  (List.range n).map (fun i => Op.back (offset cap d i))

def spell (cap : Nat) : Token → List Op
  | .lit b => [.byte b]
  | .copy d n => copy cap d n

def program (cap : Nat) (ts : List Token) := ts.flatMap (spell cap)

variable {cap d i j n : Nat}

theorem admissible (positive : 0 < d) (cap i : Nat) :
    periods cap d i*d ≤ i ∧ d ≤ offset cap d i ∧
    offset cap d i ≤ max cap d ∧ offset cap d i ≤ i+d := by
  have enough := Nat.mul_le_mul_right d (show periods cap d i ≤ i/d from Nat.min_le_right ..)
  have small := Nat.div_mul_le_self i d
  have fit : periods cap d i*d ≤ i := by omega
  rw [offset,Nat.succ_mul]
  by_cases low : d ≤ cap
  · have le : periods cap d i+1 ≤ cap/d := by
      have := (Nat.le_div_iff_mul_le positive).mpr (show 1*d ≤ cap by omega)
      unfold periods;omega
    have h := Nat.le_trans (Nat.mul_le_mul_right d le) (Nat.div_mul_le_self cap d)
    rw [Nat.succ_mul] at h;omega
  · have base : periods cap d i = 0 := by
      rw [periods,Nat.div_eq_of_lt (by omega)];simp
    rw [base,Nat.zero_mul];omega

theorem greatest (positive : 0 < d) (previous : j*d ≤ i) (room : (j+1)*d ≤ max cap d) :
    j ≤ periods cap d i := by
  rw [periods,Nat.le_min]
  refine ⟨?_,(Nat.le_div_iff_mul_le positive).mpr previous⟩
  by_cases low : d ≤ cap
  · rw [Nat.max_eq_left low,← Nat.le_div_iff_mul_le positive] at room
    omega
  · rw [Nat.max_eq_right (by omega),Nat.succ_mul] at room
    by_cases pos : 0 < j
    · have := Nat.le_mul_of_pos_left d pos;omega
    · omega

theorem copySize (cap d n : Nat) : (copy cap d n).length = n := by simp [copy]

theorem count (cap : Nat) (t : Token) : (spell cap t).length = t.size := by
  cases t with
  | lit => rfl
  | copy => exact copySize ..

theorem length (cap : Nat) (ts : List Token) :
    (program cap ts).length = (Wave.program ts).length := by
  simp [program,List.length_flatMap,count,Wave.length]

end RCompress.LZ.Wave.Shortcut

namespace RCompress.LZ.Wave.Shortcut

variable {h v : Bytes} {d i q : Nat}

theorem repeated (ok : Copy h d v) (live : i < v.length) (inside : q*d ≤ i) :
    v[i]? = (h++v)[h.length+i-(q+1)*d]? := by
  have ⟨pos,fit,rule⟩ := ok
  induction q generalizing i with
  | zero =>
    rw [Nat.zero_add,Nat.one_mul,show h.length+i-d = h.length-d+i by omega]
    exact rule i live
  | succ q ih =>
    rw [Nat.succ_mul] at inside
    have first := rule i live
    rw [List.getElem?_append_right (by omega),
        show h.length-d+i-h.length = i-d by omega] at first
    rw [first,ih (i := i-d) (by omega) (by omega),
        Nat.succ_mul (q+1),show h.length+(i-d)-(q+1)*d =
          h.length+i-((q+1)*d+d) by omega]

theorem preceding {x : Nat} (less : x < h.length+i) :
    (h++v.take i)[x]? = (h++v)[x]? := by
  by_cases old : x < h.length
  · rw [List.getElem?_append_left old,List.getElem?_append_left old]
  · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
      List.getElem?_take,ite_eq_left (by omega)]

theorem one (cap : Nat) (ok : Copy h d v) (live : i < v.length) :
    Wave.next (h++v.take i) (.back (offset cap d i)) = v[i]? := by
  obtain ⟨amount,low,_,high⟩ := admissible ok.1 cap i
  have pos := ok.1
  have fit := ok.2.1
  have len : (h++v.take i).length = h.length+i := by
    rw [List.length_append,List.length_take,Nat.min_eq_left (by omega)]
  rw [Wave.next,len,ite_eq_left (by omega),preceding (by omega)]
  exact (repeated ok live amount).symm

theorem copied (cap : Nat) (ok : Copy h d v) : execute h (copy cap d v.length) = some v := by
  apply fromTokens (copySize ..)
  intro j op hit
  have le := (List.getElem?_eq_some_iff.mp hit).choose
  rw [copySize] at le
  rw [copy,List.getElem?_map,List.getElem?_range le] at hit
  cases hit
  exact one cap ok le

end RCompress.LZ.Wave.Shortcut

namespace RCompress.LZ.Wave.Shortcut

variable {p : Limits} {h a v : Bytes} {d : Nat} {t : Token} {ts : List Token}

theorem step (cap : Nat) (ok : Step p h t v) : execute h (spell cap t) = some v := by
  cases t with
  | lit b =>
    change v = [b] at ok
    rw [ok];rfl
  | copy d n =>
    rw [spell,← ok.2.1]
    exact copied cap ok.2.2

theorem accurate (cap : Nat) (run : Expands p h ts v) :
    execute h (program cap ts) = some v := by
  induction run with
  | nil => rfl
  | cons first _ ih =>
    rw [program,List.flatMap_cons,append,step cap first,Option.bind_eq_bind,Option.bind_some]
    rw [program] at ih
    simp [ih]

theorem distance_limit (cap : Nat) (ok : Step p h t v) {z : Nat} (mem : Op.back z ∈ spell cap t) :
    0 < z ∧ z ≤ max cap p.window := by
  cases t with
  | lit => simp [spell] at mem
  | copy d n =>
    obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
    cases eq
    obtain ⟨_,le,upper,_⟩ := admissible ok.2.2.1 cap i
    have := ok.1.1
    have := ok.2.2.1
    omega

theorem bounded {cap : Nat} (safe : cap ≤ p.window) (run : Expands p h ts v)
    {z : Nat} (mem : Op.back z ∈ program cap ts) : 0 < z ∧ z ≤ p.window := by
  induction run with
  | nil => contradiction
  | cons first _ ih =>
    rw [program,List.flatMap_cons,List.mem_append] at mem
    rcases mem with earlier|later
    · simpa only [Nat.max_eq_right safe] using distance_limit cap first earlier
    · exact ih later

end RCompress.LZ.Wave.Shortcut
