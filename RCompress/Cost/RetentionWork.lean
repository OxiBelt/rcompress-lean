import RCompress.Algorithms.RetentionDP

namespace RCompress.Retention
variable {S V : Type}

/-- Number of hold-pricing calls for one eager query. -/
def reads : List (Stage S V) → Nat
  | [] => 0
  | _::tail => 1 + reads tail

def prep : List (Row S V) → Nat
  | [] => 0
  | r::rs => prep rs + r.menu.length * reads (build rs)

def work (rows : List (Row S V)) := prep rows + reads (build rows)

theorem length (rows : List (Row S V)) : (build rows).length = rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih => rw [build,List.length_cons,List.length_cons,ih]

theorem visits (rows : List (Row S V)) : reads (build rows) = rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih => rw [build,reads,ih,List.length_cons,Nat.add_comm]

theorem bound {m : Nat} (rows : List (Row S V)) (cap : ∀ r ∈ rows, r.menu.length ≤ m) :
    2*prep rows ≤ m*rows.length*(rows.length-1) := by
  induction rows with
  | nil => simp [prep]
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp cap
    have add := Nat.mul_le_mul_right rs.length head
    specialize ih tail
    rw [prep,visits,List.length_cons,Nat.add_sub_cancel,Nat.mul_succ m,Nat.add_mul]
    by_cases emp : rs.length = 0
    · simp [emp] at *;omega
    have id : m*rs.length*rs.length = m*rs.length*(rs.length-1)+m*rs.length := by
      conv => lhs;rhs;rw [show rs.length = (rs.length-1)+1 by omega]
      rw [Nat.mul_succ]
    omega

theorem quadratic {m : Nat} (rs : List (Row S V)) (cap : ∀ r ∈ rs, r.menu.length ≤ m) :
    work rs ≤ rs.length + (m*rs.length*(rs.length-1))/2 := by
  rw [work,visits];have := bound rs cap;omega

/-- Count visits without constructing a single codebook query. -/
def measure : List (Row S V) → Nat × Nat
  | [] => (0,0)
  | r::rs =>
    let q := measure rs
    (q.1 + 1,q.2 + r.menu.length*q.1)

theorem measured (rs : List (Row S V)) :
    measure rs = (rs.length,prep rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [measure,ih,prep,visits,List.length_cons]

theorem exactCount (rs : List (Row S V)) :
    (measure rs).1 + (measure rs).2 = work rs := by
  rw [measured,work,visits];exact Nat.add_comm ..

theorem saturated {m : Nat} (rows : List (Row S V)) (full : ∀ r ∈ rows, r.menu.length = m) :
    2*prep rows = m*rows.length*(rows.length-1) := by
  induction rows with
  | nil => simp [prep]
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp full
    specialize ih tail
    rw [prep,visits,List.length_cons,Nat.add_sub_cancel,head,Nat.mul_succ m,Nat.add_mul]
    by_cases emp : rs.length = 0
    · simp [emp] at *;omega
    have id : m*rs.length*rs.length = m*rs.length*(rs.length-1)+m*rs.length := by
      conv => lhs;rhs;rw [show rs.length = (rs.length-1)+1 by omega]
      rw [Nat.mul_succ]
    omega

end RCompress.Retention
