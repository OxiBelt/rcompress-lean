import RCompress.Algorithms.Waves.DirectJump

namespace RCompress.LZ.Wave.Direct.Immediate

def ops (v : Bytes) := v.map Op.byte

theorem exact (v h : Bytes) : execute h (ops v) = some v := by
  induction v generalizing h with
  | nil => rfl
  | cons x xs ih =>
    simp [ops,execute,next] at *
    rw [ih];rfl

theorem legal {v : Bytes} {w : Nat} (large : 0 < v.length) (fit : v.length ≤ w) :
    Allows (mode w) (ops v) := by
  apply Direct.exact.mpr
  refine ⟨by simpa [ops],lanes.mpr ?_⟩
  intro i x hit
  rw [ops,List.getElem?_map] at hit
  obtain ⟨b,mem,rfl⟩ := Option.map_eq_some_iff.mp hit
  have := (List.getElem?_eq_some_iff.mp mem).choose
  rw [capacity];omega

variable {xs : List Op} {us : List Wave.Task} {w : Nat} {v : Bytes}

/-- The same cuts work after replacing all dependencies by supplied values. -/
theorem reuse (plan : Schedule [mode w] xs us) (len : v.length = xs.length) :
    Schedule [mode w] (ops v) us := by
  induction plan generalizing v with
  | nil =>
    have empty := List.eq_nil_of_length_eq_zero len
    subst v;exact .nil
  | @issue x y m rest yes allowed _ ih =>
    obtain rfl := List.mem_singleton.mp yes
    rw [List.length_append] at len
    have size : (v.take x.length).length = x.length := by
      rw [List.length_take];omega
    have block := Direct.exact.mp allowed
    have ok := legal (v := v.take x.length) (w := w) (by rw [size];exact block.1)
      (by rw [size];have := block.2.width (Nat.zero_le _);omega)
    have tail := ih (v := v.drop x.length) (by rw [List.length_drop];omega)
    have join := Schedule.issue (List.mem_singleton.mpr rfl) ok tail
    rw [ops,List.length_map,size,ops,← List.map_append,List.take_append_drop] at join
    exact join

def issues (w : Nat) (v : Bytes) := count w (ops v)

theorem optimal (wide : 0 < w) (v : Bytes) :
    let tasks := plan w (ops v)
    Schedule [mode w] (ops v) tasks ∧ tasks.length = issues w v ∧
    perform [mode w] [] (ops v) tasks = some v := by
  have ⟨legal,cost,_⟩ := Direct.optimal (live (exact v []) wide)
  exact ⟨legal,cost,legal.execute (exact v [])⟩

theorem cheapest (plan : Schedule [mode w] xs us) (len : v.length = xs.length) :
    issues w v ≤ us.length := lower (reuse plan len)

theorem scan_eq (wide : 0 < w) (v : Bytes) (s : Carry) :
    scan w s (ops v) = jump s w v.length := by
  induction v generalizing s with
  | nil => rw [List.length_nil,zero];rfl
  | cons b bs ih =>
    rw [List.length_cons,front s wide,← ih]
    rfl

theorem formula (wide : 0 < w) (v : Bytes) : issues w v = rounds w v.length := by
  rw [issues,count,scan_eq wide,price]
  simp [start]

end RCompress.LZ.Wave.Direct.Immediate
