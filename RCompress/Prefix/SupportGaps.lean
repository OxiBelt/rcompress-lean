import RCompress.Prefix.ForcedLeaves

namespace RCompress.PrefixCode.PM.Gaps

/-- One gap length for each observed symbol, including a possible
    initial gap. No trailing inactive segment needs a marker. -/
def bump : List Nat → List Nat
  | [] => []
  | g::gs => (g+1)::gs

def gaps : Prices → List Nat
  | [] => []
  | 0::xs => bump (gaps xs)
  | (_+1)::xs => 0::gaps xs

def render (n : Nat) : List Nat → List Nat
  | [] => []
  | g::gs => List.replicate g (if g ≤ n then 1 else 0) ++ 1 :: render n gs

def mask (n : Nat) (hist : Prices) :=
  let row := render n (gaps hist)
  row ++ List.replicate (hist.length-row.length) 0

variable {n i g : Nat} {gs hist : List Nat}

theorem dimensions (hist : Prices) :
    (gaps hist).length = (active hist).length ∧
    (gaps hist).sum + (gaps hist).length ≤ hist.length := by
  induction hist with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    cases x with
    | zero =>
      rw [gaps,active_zero,List.length_cons]
      cases e : gaps xs with
      | nil => simp [e] at ih;simp [bump,← ih]
      | cons g gs =>
        rw [e,List.length_cons,List.sum_cons] at ih
        rw [bump,List.length_cons,List.sum_cons]
        omega
    | succ x =>
      rw [gaps,active_cons,List.length_cons,List.length_cons,List.length_cons,List.sum_cons];omega

theorem extent (n : Nat) (gs : List Nat) : (render n gs).length = gs.sum + gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [render,List.length_append,List.length_replicate,List.length_cons,ih,
      List.length_cons,List.sum_cons];omega

theorem length (n : Nat) (hist : Prices) : (mask n hist).length = hist.length := by
  simp only [mask,List.length_append,List.length_replicate,extent]
  exact Nat.add_sub_of_le (dimensions hist).2

theorem start_zero (g : Nat) (gs : List Nat) :
    render 0 (g::gs) = List.replicate g 0 ++ 1 :: render 0 gs := by
  cases g <;> simp [render]

theorem shift (gs : List Nat) (i : Nat) :
    width (render 0 (bump gs)) (i+1) = width (render 0 gs) i := by
  cases gs with
  | nil => rfl
  | cons g gs =>
    rw [bump,start_zero,start_zero g,List.replicate_succ,List.cons_append]
    rfl

theorem origin (hist : Prices) (i : Nat) :
    0 < width (render 0 (gaps hist)) i ↔ 0 < width hist i := by
  induction hist generalizing i with
  | nil => rfl
  | cons h hist ih =>
    cases h with
    | zero =>
      rw [gaps]
      cases i with
      | zero =>
        cases gaps hist with
        | nil => simp [bump,render,width]
        | cons g gs => rw [bump,start_zero,List.replicate_succ,List.cons_append];rfl
      | succ i => rw [shift];exact ih i
    | succ h =>
      rw [gaps,start_zero]
      cases i with
      | zero => simp [width]
      | succ i => exact ih i

theorem extend (n : Nat) (gs : List Nat) :
    Covers (render 0 gs) (render n gs) := by
  induction gs with
  | nil => exact fun _ h => h
  | cons g gs ih =>
    rw [start_zero,render.eq_2 n]
    intro i pos
    by_cases less : i < g
    · simp [width,List.getElem?_append_left (by simpa using less :
        i < (List.replicate g 0).length),List.getElem?_replicate_of_lt less] at pos
    · have past : g ≤ i := by omega
      rw [width,List.getElem?_append_right (by simpa using past :
        (List.replicate g 0).length ≤ i),List.length_replicate] at pos
      rw [width,List.getElem?_append_right (by simpa using past :
        (List.replicate g (if g ≤ n then 1 else 0)).length ≤ i),List.length_replicate]
      cases eq : i-g with
      | zero => exact Nat.zero_lt_succ _
      | succ j => rw [eq] at pos;exact ih j pos

theorem covers (n : Nat) (hist : Prices) : Covers hist (mask n hist) := by
  intro i live
  have hit := extend n (gaps hist) i ((origin hist i).mpr live)
  simp only [mask,width,List.getElem?_append_left (width_pos hit)]
  exact hit

end RCompress.PrefixCode.PM.Gaps
