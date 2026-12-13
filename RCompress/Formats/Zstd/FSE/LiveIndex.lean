import RCompress.Formats.Zstd.FSE.Layout

namespace RCompress.Zstd.FSE.Compact

abbrev Entries := List (Nat × Int)

def entries (start : Nat) : Distribution → Entries
  | [] => []
  | x::ps =>
    if x = 0 then entries (start+1) ps
    else (start,x) :: entries (start+1) ps

def strip (ps : Distribution) := ps.filter (· != 0)

/-- A proof map, extended monotonically beyond its active domain.
    The executable uses just the finite entry array. -/
def original (start : Nat) : Distribution → Nat → Nat
  | [], i => start+i
  | x::ps, i =>
    if x = 0 then original (start+1) ps i
    else if i = 0 then start else original (start+1) ps (i-1)

variable {ps : Distribution} {start i j n : Nat}

theorem values (ps : Distribution) (start : Nat) :
    (entries start ps).map Prod.snd = strip ps := by
  induction ps generalizing start with
  | nil => rfl
  | cons x ps ih => by_cases zero : x = 0 <;> simp [entries,zero,ih,strip]

theorem gaps (ps : Distribution) (start n : Nat) :
    entries start (List.replicate n 0 ++ ps) = entries (start+n) ps := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,entries,ite_eq_left rfl,ih,
      show start+1+n = start+n.succ by omega]

theorem floor (start : Nat) (ps : Distribution) (i : Nat) : start ≤ original start ps i := by
  induction ps generalizing start i with
  | nil => simp [original]
  | cons x ps ih =>
    rw [original];split
    · exact Nat.le_trans (Nat.le_succ _) (ih _ _)
    · split
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) (ih _ _)

theorem order (start : Nat) (ps : Distribution) (lt : i < j) :
    original start ps i < original start ps j := by
  induction ps generalizing i j start with
  | nil => rw [original,original];omega
  | cons x ps ih =>
    rw [original,original];split
    · exact ih _ lt
    rw [ite_eq_right (by omega : j ≠ 0)]
    split
    · exact floor ..
    · exact ih _ (by omega)

theorem stored (ps : Distribution) (start : Nat) (lt : i < (strip ps).length) :
    ((entries start ps).map Prod.fst)[i]? = some (original start ps i) := by
  induction ps generalizing start i with
  | nil => contradiction
  | cons x ps ih =>
    by_cases zero : x = 0
    · subst x;simp only [strip,List.filter_cons,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at lt
      rw [entries,original,ite_eq_left rfl,ite_eq_left rfl]
      exact ih _ lt
    · rw [strip,List.filter_cons,ite_eq_left (bne_iff_ne.mpr zero),List.length_cons] at lt
      rw [entries,original,ite_eq_right zero,ite_eq_right zero,List.map_cons]
      cases i with
      | zero => rfl
      | succ i => exact ih _ (Nat.lt_of_succ_lt_succ lt)

theorem fit (ok : Fits n ps) : Fits n (strip ps) := by
  induction ps generalizing n with
  | nil => exact ok
  | cons x ps ih =>
    rw [Fits] at ok
    rw [strip,List.filter_cons]
    by_cases zero : x = 0
    · subst x;exact ih ok.2.2.2
    · rw [ite_eq_left (bne_iff_ne.mpr zero),Fits]
      exact ⟨ok.1,ok.2.1,ok.2.2.1,ih ok.2.2.2⟩

end RCompress.Zstd.FSE.Compact
