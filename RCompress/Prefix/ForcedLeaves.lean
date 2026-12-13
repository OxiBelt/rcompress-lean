import RCompress.Prefix.Sparse

namespace RCompress.PrefixCode.PM

/-- Positive mask entries force active leaves. A forced leaf may
    have zero cost. No fictitious occurrences are added. -/
def forced (mask hist : Prices) (d : Nat) :=
  insertZeros mask (dense (compress mask hist) d)

variable {mask hist ws : Prices} {d : Nat}

theorem compress_length (mask hist : Prices) :
    (compress mask hist).length = (active mask).length := by
  induction mask generalizing hist with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [compress,ih]

theorem selected_cost (covers : Covers hist mask) (same : mask.length = hist.length)
    (ws : Prices) : pathCost (compress mask hist) (compress mask ws) = pathCost hist ws := by
  induction hist generalizing mask ws with
  | nil =>
    have eq : mask = [] := List.length_eq_zero_iff.mp same
    subst mask;rfl
  | cons x xs ih =>
    cases mask with
    | nil => contradiction
    | cons k ks =>
      have later := ih covers.later (Nat.succ.inj same) ws.tail
      rw [List.tail_cons] at later
      cases k with
      | zero =>
        have none : x = 0 := by
          by_cases z : x = 0
          · exact z
          · have bad := covers 0 (show 0 < width (x::xs) 0 from Nat.pos_of_ne_zero z)
            exact False.elim (Nat.not_lt_zero _ bad)
        subst x
        rw [compress,compress,List.tail_cons,later]
        cases ws <;> simp [pathCost]
      | succ k =>
        rw [compress,compress,path_cons,List.tail_cons,later]
        cases ws <;> simp [pathCost]

theorem project_insert (size : ws.length = (active mask).length) :
    compress mask (insertZeros mask ws) = ws := by
  induction mask generalizing ws with
  | nil => have e : ws = [] := List.length_eq_zero_iff.mp size;subst ws;rfl
  | cons k ks ih =>
    cases k with
    | zero => exact ih (by simpa using size)
    | succ k =>
      rw [active_cons,List.length_cons] at size
      cases ws with
      | nil => contradiction
      | cons d ds => simp [compress,insertZeros,ih (Nat.succ.inj size)]

theorem forced_ok (depth : 0 < d) (room : (active mask).length ≤ 2^d)
    (many : 2 ≤ (active mask).length) (hist : Prices) :
    let ws := forced mask hist d
    ws.length = mask.length ∧ Fits ws d ∧ used ws d = 2^d ∧
      ∀ i, 0 < width ws i ↔ 0 < width mask i := by
  have cap : (compress mask hist).length ≤ 2^d := by rwa [compress_length]
  obtain ⟨len,live,full⟩ := dense_ok depth cap
  rw [compress_length] at len full
  rw [ite_eq_right (by omega)] at full
  obtain ⟨filled,_,subset,_⟩ := reinsert (weights := mask) len d
  rw [full] at filled
  refine ⟨insert_length ..,⟨Nat.le_of_eq filled,?_⟩,filled,insert_support len (fun _ m => (live _ m).1)⟩
  intro x m
  rcases subset _ m with rfl|h
  · exact Nat.zero_le _
  · exact (live x h).2

theorem forced_min (depth : 0 < d) (room : (active mask).length ≤ 2^d)
    (covers : Covers hist mask) (same : mask.length = hist.length)
    (ok : Fits ws d) (required : Covers mask ws) :
    pathCost hist (forced mask hist d) ≤ pathCost hist ws := by
  have cap : (compress mask hist).length ≤ 2^d := by rwa [compress_length]
  obtain ⟨sub,len,positive,_⟩ := projection required
  have eq := (dense_ok depth cap).1.trans (compress_length mask hist)
  rw [← selected_cost covers same,← selected_cost covers same ws,forced,
    project_insert (mask := mask) eq]
  exact dense_min depth cap (len.trans (compress_length _ _).symm) (Fits_sublist ok sub) positive

end RCompress.PrefixCode.PM
