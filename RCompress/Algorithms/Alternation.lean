import RCompress.Cost.FrozenOptimum

namespace RCompress.Brotli.Encode.Optimal

def price (x : Candidate) := charge x.mode x.books x.packets

def prefer (current challenge : Candidate) :=
  if price challenge < price current then challenge else current

def refit (method : Method) (frozen : Candidate) : Option Candidate := do
  let fresh ← train method frozen.mode frozen.packets
  return ⟨frozen.mode,frozen.packets,fresh⟩

def turn (method : Method) (ps : List Phrase) (x : Candidate) : Option Candidate := do
  let frozen ← refinePlan x.mode x.books ps
  let fresh ← refit method frozen
  return prefer frozen fresh

/-- A stable price stops the search. A finite pass budget limits work
    even when each new alphabet gives a small improvement. -/
def repeatFit (method : Method) (ps : List Phrase) (x : Candidate) : Nat → Option Candidate
  | 0 => some x
  | gas+1 => do
    let next ← turn method ps x
    if price next < price x then repeatFit method ps next gas else some x

variable {x y : Candidate} {ps : List Phrase} {w : Nat} {method : Method}

theorem picked (a : x.Suitable ps) (b : y.Suitable ps) :
    (prefer x y).Suitable ps ∧ price (prefer x y) = min (price x) (price y) := by
  rw [prefer];split
  · exact ⟨b,by omega⟩
  · exact ⟨a,by omega⟩

theorem fit (method : Method) (ok : x.Suitable ps) :
    ∃ y, refit method x = some y ∧ y.Suitable ps ∧ y.packets = x.packets ∧ y.mode = x.mode := by
  obtain ⟨⟨t,valid⟩,_⟩ := ok
  obtain ⟨plan,hit,ready⟩ := trained method valid
  exact ⟨⟨x.mode,x.packets,plan⟩,by simp [refit,hit],⟨⟨t,valid⟩,ready⟩,rfl,rfl⟩

theorem next (method : Method) (width : legal w) (valid : ∀ q ∈ ps, Feasible w q)
    (ok : x.Suitable ps) :
    ∃ y, turn method ps x = some y ∧ y.Suitable ps ∧ price y ≤ price x := by
  obtain ⟨frozen,solved,legal,_,_,lower,_⟩ := optimize width valid ok
  obtain ⟨fresh,trained,solid,_⟩ := fit method legal
  obtain ⟨good,eq⟩ := picked legal solid
  exact ⟨_,by simp [turn,solved,trained],good,
    by rw [eq];exact Nat.le_trans (Nat.min_le_left ..) lower⟩

theorem bounded (method : Method) (width : legal w) (valid : ∀ q ∈ ps, Feasible w q)
    (ok : x.Suitable ps) (gas : Nat) :
    ∃ y, repeatFit method ps x gas = some y ∧ y.Suitable ps ∧ price y ≤ price x := by
  induction gas generalizing x with
  | zero => exact ⟨x,rfl,ok,Nat.le_refl _⟩
  | succ gas ih =>
    obtain ⟨a,found,accepted,le⟩ := next method width valid ok
    simp only [repeatFit,found,Option.bind_eq_bind,Option.bind_some]
    split
    · obtain ⟨y,result,sound,better⟩ := ih accepted
      exact ⟨y,result,sound,Nat.le_trans better le⟩
    · exact ⟨x,rfl,ok,Nat.le_refl _⟩

def stable (method : Method) (ps : List Phrase) (x : Candidate) :=
  ∃ y, turn method ps x = some y ∧ price y = price x

/-- With a sufficiently large budget the result has no improving
    next pass under this exact deterministic update. This is a
    price fixed point for one policy. -/
theorem ends (width : legal w) (valid : ∀ q ∈ ps, Feasible w q) (ok : x.Suitable ps)
    (gas : Nat) (fuel : price x ≤ gas) (result : repeatFit method ps x gas = some y) :
    stable method ps y := by
  induction gas generalizing x with
  | zero =>
    cases result
    obtain ⟨z,hit,_,low⟩ := next method width valid ok
    exact ⟨z,hit,by omega⟩
  | succ gas ih =>
    obtain ⟨z,hit,better,le⟩ := next method width valid ok
    simp only [repeatFit,hit,Option.bind_eq_bind,Option.bind_some] at result
    split at result
    · exact ih better (by omega) result
    · cases result;exact ⟨z,hit,by omega⟩

theorem monotone (width : legal w) (valid : ∀ q ∈ ps, Feasible w q) (ok : x.Suitable ps)
    {lo hi : Nat} (le : lo ≤ hi) {a b : Candidate}
    (short : repeatFit method ps x lo = some a) (long : repeatFit method ps x hi = some b) :
    noMore b a := by
  induction lo generalizing hi x with
  | zero =>
    cases short
    obtain ⟨z,hit,_,low⟩ := bounded method width valid ok hi
    rw [long] at hit;cases hit;exact low
  | succ lo ih =>
    cases hi with
    | zero => omega
    | succ hi =>
      obtain ⟨z,hit,better,_⟩ := next method width valid ok
      simp only [repeatFit,hit,Option.bind_eq_bind,Option.bind_some] at short long
      split at short
      next win =>
        rw [ite_eq_left win] at long
        exact ih better (by omega) short long
      next stop =>
        rw [ite_eq_right stop] at long
        cases short;cases long;exact Nat.le_refl _

def iterate {w : Nat} (method : Method) (gas : Nat) (base : Pipeline w) : Pipeline w where
  solve ps := do
    let x ← base.solve ps
    repeatFit method ps x gas
  valid width ps valid := by
    obtain ⟨x,hit,ok⟩ := base.valid width ps valid
    obtain ⟨y,yes,done,_⟩ := bounded method width valid ok gas
    exact ⟨_,by simp [hit,yes],done⟩

end RCompress.Brotli.Encode.Optimal
