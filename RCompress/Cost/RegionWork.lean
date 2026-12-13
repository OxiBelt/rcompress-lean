import RCompress.Cost.RegionDebt

namespace RCompress.Brotli.Encode.Optimal
open Cache

/-- Count tested row positions in the compiled single-frame dispatch.
    Empty regions need only the terminal answer. -/
def checks (n : Nat) := if n = 1 then 1 else 8*n

def slots (v : Live) (held : Nat) : List Phrase → Nat
  | [] => checks held
  | q::ps =>
    let z := fast v q
    if z.allowed == Cache.empty then checks (held+1) + slots z 0 ps
    else slots z (held+1) ps

def metered (m : Config) (p : Rates) (s : Cursor) : List Phrase → Nat
  | [] => checks s.pending.frames.length
  | q::ps =>
    let staged := s.pending.add q
    (if staged.ready then checks staged.frames.length else 0) + metered m p (feed m p s q) ps

theorem corresponds (m : Config) (p : Rates) (s : Cursor) (ps : List Phrase) :
    metered m p s ps = slots s.pending.now s.pending.frames.length ps := by
  induction ps generalizing s with
  | nil => rfl
  | cons q ps ih =>
    rw [metered,ih,act,count,slots]
    dsimp only [Pending.ready,Pending.add,List.length_cons]
    split <;> simp_all

def remaining (s : Shape) := debt s + if s == Cache.empty then 0 else 1

def surcharge (v : Live) : Phrase → Nat
  | .back _ d _ => if d = v.base.last then 4 else 0
  | .tail _ => 1

def extraWork (v : Live) : List Phrase → Nat
  | [] => 0
  | q::ps => surcharge v q + extraWork (fast v q) ps

theorem workLaw (v : Live) (q : Phrase) :
    let z := (fast v q).allowed
    remaining z + (if v.allowed == Cache.empty && z == Cache.empty then 0 else 1) ≤
      remaining v.allowed+surcharge v q := by
  have all : ∀ i : Fin 24, ∀ same : Bool,
      let s := shape i
      let z := s.tick same
      remaining z + (if s == Cache.empty && z == Cache.empty then 0 else 1) ≤
        remaining s + (if same then 4 else 0) := by decide +kernel
  rw [fast_eq]
  cases q with
  | tail => by_cases eq : v.allowed == Cache.empty <;> simp [Live.next,surcharge,eq]
  | back xs d n =>
    by_cases eq : d = v.base.last <;>
      simpa [Live.next,surcharge,shape_rank,eq] using all v.allowed.rank (decide (d = v.base.last))

theorem amortized (ps : List Phrase) (v : Live) (n : Nat)
    (sealed : v.allowed == Cache.empty → n = 0) :
    slots v n ps ≤ 8*n + ps.length + 7*(remaining v.allowed + extraWork v ps) ∧
    n + ps.length ≤ slots v n ps ∧ slots v n ps ≤ 8*(n+ps.length) := by
  induction ps generalizing v n with
  | nil =>
    rw [slots,List.length_nil,checks];split <;> omega
  | cons q ps ih =>
    have h := workLaw v q
    rw [slots,List.length_cons,extraWork]
    by_cases clear : (fast v q).allowed == Cache.empty
    · have next := ih (fast v q) 0 (by simp)
      simp only [clear,↓reduceIte,Bool.and_true] at h ⊢
      rw [checks]
      by_cases prev : v.allowed == Cache.empty
      · have := sealed prev
        simp only [prev,↓reduceIte] at h;split <;> omega
      · simp only [prev,Bool.false_eq_true,↓reduceIte] at h;split <;> omega
    · have next := ih (fast v q) (n+1) (fun w => False.elim (clear w))
      simp only [clear,↓reduceIte,Bool.and_false,Bool.false_eq_true] at h ⊢
      omega

theorem regionBound (r : Recent) (ps : List Phrase) :
    let count := slots (Cache.initial r) 0 ps
    ps.length ≤ count ∧ count ≤ min (8*ps.length)
      (ps.length + 7*extraWork (Cache.initial r) ps) := by
  have h := amortized ps (Cache.initial r) 0 (by simp)
  rw [show remaining (Cache.initial r).allowed = 0 by rfl] at h
  simp only [Nat.min_def];split <;> omega

def debited (v : Live) (held accumulated : Nat) : List Phrase → Nat
  | [] => accumulated + checks held
  | q::ps =>
    let z := fast v q
    if z.allowed == Cache.empty then debited z 0 (accumulated+checks (held+1)) ps
    else debited z (held+1) accumulated ps

theorem stacked (v : Live) (held charge : Nat) (ps : List Phrase) :
    debited v held charge ps = charge + slots v held ps := by
  induction ps generalizing v held charge with
  | nil => rfl
  | cons q ps ih =>
    rw [debited,slots]
    split <;> simp_all [Nat.add_assoc]

/-- At four phrases both caps can be equalities, including the
    coefficient on an isolated repeated distance. -/
def pattern : List Phrase := [.back [] 4 2,.back [] 5 2,.back [] 6 2,.back [] 7 2]

theorem sharp :
    extraWork (Cache.initial {}) pattern = 4 ∧
    slots (Cache.initial {}) 0 pattern = 32 ∧
    slots (Cache.initial {}) 0 pattern.tail = 3 := by decide +kernel

end RCompress.Brotli.Encode.Optimal
