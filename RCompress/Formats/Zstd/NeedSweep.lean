import RCompress.Formats.Zstd.SequenceNeed

namespace RCompress.Zstd.Footprint

/-- Absolute position, repeats, literals still present, three maxima
    and emitted bytes. Each successful transition advances a single
    sequence. No literal or match bytes are constructed. -/
def sweep (p : Nat) (r : Repeats) (left : Nat) (acc : Need) (count : Nat) :
    List Sequence → Option Footprint
  | [] => some ⟨acc,count+left,r⟩
  | q :: qs =>
    match resolve r q.literals q.offset with
    | none => none
    | some s =>
      if sized q ∧ q.literals ≤ left ∧ 0 < s.first then
        sweep (p+q.literals+q.length) s (left-q.literals)
          (acc.join (.atMatch (p+q.literals) s.first)) (count+q.literals+q.length) qs
      else none

def attach (acc : Need) (count : Nat) (a : Footprint) : Footprint :=
  ⟨acc.join a.need,count+a.count,a.last⟩

theorem sweep_eq (p : Nat) (r : Repeats) (left : Nat) (acc : Need) (count : Nat)
    (qs : List Sequence) :
    sweep p r left acc count qs = (probe p r left qs).map (attach acc count) := by
  induction qs generalizing p r left acc count with
  | nil => simp [probe,sweep,attach]
  | cons q qs ih =>
    rw [probe,sweep]
    cases tr : resolve r q.literals q.offset with
    | none => rfl
    | some s =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      split
      next =>
        rw [ih]
        cases probe (p+q.literals+q.length) s (left-q.literals) qs <;>
          simp [first,attach,Need.join_assoc,Nat.add_assoc]
      next => rfl

def scan (p : Nat) (r : Repeats) (left : Nat) (qs : List Sequence) :=
  sweep p r left .zero 0 qs

theorem scan_eq : scan = probe := by
  funext p r left qs
  rw [scan,sweep_eq]
  cases probe p r left qs <;> simp [attach]

variable {a : Footprint} {p left : Nat} {r : Repeats} {qs : List Sequence}

/-- A word-width budget for the three running counts. The dictionary
    and window coordinates also depend on the initial repeats and the
    explicit offset values. -/
theorem progress (got : scan p r left qs = some a) :
    left + 3*qs.length ≤ a.count ∧ a.count ≤ left + 131074*qs.length ∧
    a.need.both ≤ p+a.count := by
  rw [scan_eq] at got
  induction qs generalizing p r left a with
  | nil => cases got; simp [Need.both,Need.zero]
  | cons q qs ih =>
    obtain ⟨s,b,_,⟨_,lo,hi⟩,le,_,more,rfl⟩ := cons_iff.mp got
    obtain ⟨small,large,window⟩ := ih more
    have bound := Need.both_match (p+q.literals) s.first
    unfold Need.both at window bound
    simp only [List.length_cons,first,Need.both,Need.join]
    omega

end RCompress.Zstd.Footprint
