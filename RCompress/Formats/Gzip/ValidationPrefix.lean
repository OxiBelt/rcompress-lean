import RCompress.Formats.Gzip.ValidationReuse

namespace RCompress.Gzip.Subfields.Check.General

/-- Strictly after the first payload byte and before the next record. -/
def inside (i d j : Nat) := decide (i+4 < j ∧ j < i+4+d)

def charge (i d : Nat) (s : List Nat) := (s.filter (inside i d)).length
def outside (i d : Nat) (s : List Nat) := s.filter (fun j => !inside i d j)

theorem account (i d : Nat) (s : List Nat) :
    charge i d s + (outside i d s).length = s.length := by
  unfold charge outside
  induction s with
  | nil => rfl
  | cons j s ih =>
    cases h : inside i d j <;> simp [h] <;> omega

theorem kept {i d j : Nat} {s : List Nat} (h : j ≤ i+4 ∨ i+4+d ≤ j) :
    j ∈ outside i d s ↔ j ∈ s := by
  simp [outside,inside];intro;exact h

variable {s : List Nat} {i : Nat} {x y l h : UInt8} {bs : Bytes}

theorem visits (yes : Forces s i (x::y::l::h::bs)) (free : i+3 ∉ s)
    (limit : (x::y::l::h::bs).length < 65536) : 765 ≤ charge i (amount l 255) s := by
  obtain ⟨sites,nd,sub,len,space⟩ := Landing.charged yes free limit
  rw [← len]
  apply nd.length_le_of_subset
  intro j mem
  obtain ⟨left,right⟩ := space j mem
  refine List.mem_filter.mpr ⟨sub mem,decide_eq_true ?_⟩
  rw [nextAt] at right
  unfold amount
  rw [show (255 : UInt8).toNat = 255 from rfl]
  omega

/-- All exterior bytes except the high length byte, given for free. -/
def side (i d n : Nat) := (outside i d (List.range (i+n))).filter fun j => j != i+3

theorem no_high (i d n : Nat) : i+3 ∉ side i d n := by simp [side]

theorem no_price (i d n : Nat) : (side i d n).filter (inside i d) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro j hit
  have h := (List.mem_filter.mp (List.mem_filter.mp hit).1).2
  simpa using h

theorem exterior (i d n j : Nat) (bound : j < n) (h : j ≠ 3)
    (edge : j ≤ 4 ∨ 4+d ≤ j) : i+j ∈ side i d n := by
  apply List.mem_filter.mpr
  exact ⟨(kept (by omega)).mpr (List.mem_range.mpr (by omega)),by simp;omega⟩

end RCompress.Gzip.Subfields.Check.General

namespace RCompress.Gzip.Subfields.Check.General

variable {i : Nat} {x y l h : UInt8} {bs : Bytes}

theorem opponent {pre : List Nat} (free : i+3 ∉ pre)
    (low : charge i (amount l 255) pre < 765)
    (limit : (x::y::l::h::bs).length < 65536) :
    let a := x::y::l::h::bs
    ∃ other : Bytes, other.length = a.length ∧ accept other ≠ true ∧
      Seen pre i a other ∧ ∀ j, j ≠ 3 → (j ≤ 4 ∨ 4+amount l 255 ≤ j) → a[j]? = other[j]? := by
  intro a
  let d := amount l 255
  let ext := side i d a.length
  have no : ¬Forces (pre++ext) i a := by
    intro certified
    have missed : i+3 ∉ pre++ext := fun hit =>
      (List.mem_append.mp hit).elim free (no_high i d a.length)
    have many := visits certified missed limit
    unfold charge at many low
    rw [List.filter_append,no_price,List.append_nil] at many
    exact Nat.not_lt_of_ge many low
  apply Classical.byContradiction
  intro missing
  apply no
  intro other len eq
  by_cases accept' : accept other = true
  · exact accept'
  · apply False.elim
    apply missing
    refine ⟨other,len,accept',fun j mem => eq j (List.mem_append.mpr (.inl mem)),?_⟩
    intro j ne edge
    by_cases inside : j < a.length
    · exact eq j (List.mem_append.mpr (.inr (exterior i d a.length j inside ne edge)))
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem paid_append (i d : Nat) (xs ys : List Nat) :
    charge i d (xs++ys) = charge i d xs+charge i d ys := by
  simp [charge]

theorem paid_cons (i d j : Nat) (s : List Nat) :
    charge i d (j::s) = charge i d s+(inside i d j).toNat := by
  cases eq : inside i d j <;> simp [charge,eq]

theorem cut {d n : Nat} {s : List Nat} (budget : n < charge i d s) :
    ∃ pre j post, s = pre ++ j::post ∧ charge i d pre = n ∧ inside i d j := by
  induction s generalizing n with
  | nil => simp [charge] at budget
  | cons a s ih =>
    rw [paid_cons] at budget
    cases here : inside i d a with
    | false =>
      obtain ⟨pre,j,post,eq,fee,paid⟩ := ih (n := n) (by simpa [here] using budget)
      exact ⟨a::pre,j,post,by rw [eq];rfl,by simp [paid_cons,fee,here],paid⟩
    | true =>
      cases n with
      | zero => exact ⟨[],a,s,rfl,rfl,here⟩
      | succ n =>
        obtain ⟨pre,j,post,eq,fee,paid⟩ := ih (n := n) (by simpa [here] using budget)
        exact ⟨a::pre,j,post,by rw [eq];rfl,by simp [paid_cons,fee,here],paid⟩

end RCompress.Gzip.Subfields.Check.General

namespace RCompress.Gzip.Subfields.Check.General
open Wire.Observation

theorem path {p : Reader} {a b : Bytes} {pre post : List Nat} {j : Nat}
    (trace : (p.run a).2 = pre ++ j::post) (same : Agree pre a b) :
    ∃ rest, (p.run b).2 = pre ++ j::rest := by
  induction pre generalizing p with
  | nil =>
    cases p with
    | done => contradiction
    | ask k f =>
      simp only [List.nil_append,Reader.run,List.cons.injEq] at trace
      exact ⟨_,by rw [Reader.run,List.nil_append,trace.1]⟩
  | cons i pre ih =>
    cases p with
    | done => contradiction
    | ask k f =>
      simp only [List.cons_append,Reader.run,List.cons.injEq] at trace
      obtain ⟨rfl,e⟩ := trace
      obtain ⟨rest,hit⟩ := ih e (fun j mem => same j (List.mem_cons_of_mem _ mem))
      exact ⟨rest,by rw [Reader.run,← same k (List.mem_cons_self ..),hit,List.cons_append]⟩

theorem transfer {p : Reader} {a b : Bytes} {pre post : List Nat} {j i d : Nat}
    (trace : (p.run a).2 = pre ++ j::post) (same : Agree pre a b) (paid : inside i d j) :
    charge i d pre < charge i d (p.run b).2 := by
  obtain ⟨rest,hit⟩ := path trace same
  rw [hit,paid_append,paid_cons,paid,Bool.toNat_true]
  omega

end RCompress.Gzip.Subfields.Check.General
