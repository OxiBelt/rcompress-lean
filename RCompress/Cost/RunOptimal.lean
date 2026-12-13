import RCompress.Spec.RunClassify

namespace RCompress.Brotli.Run
open Wire

variable {w n l k : Nat} {ops : List Op} {p : Prices} {c : Code} {r t : Repetition}

theorem Counts.account (h : Counts w ops l k) (p : Prices) :
    charge p ops = (rates p w).pay l k := by
  induction h with
  | nil => simp [charge,Rates.pay]
  | direct eq _ ih | chain eq _ ih =>
    simp only [charge,rates,Rates.pay,List.map_cons,eq,List.sum_cons,Nat.mul_succ] at *
    omega

theorem Counts.allows (h : Counts w ops l k) (use : Offered p ops) :
    (rates p w).allows l k := by
  induction h with
  | nil => simp [Rates.allows]
  | direct eq _ ih | chain eq _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp use
    rw [eq] at head
    specialize ih tail
    simp [rates,amount,Rates.allows,head] at ih ⊢
    exact ih

theorem Counts.wire (h : Counts w ops l k) (c : Code) :
    (encode c ops).length =
      ((c.word w).length + extraBits w)*l + ((c.word (tag w)).length + extraBits (tag w))*k := by
  induction h with
  | nil => simp [encode]
  | direct eq _ ih | chain eq _ ih =>
    simp only [encode,List.flatMap_cons,List.length_append,Op.wire,eq,low_length,Nat.mul_succ] at *
    omega

def pick (p : Prices) (v w n : Nat) :=
  (best (radix (tag w)) n (minimum v w) (rates p w)).map fun k => program v w n k

def Optimal (p : Prices) (r : Repetition) (w n : Nat) (ops : List Op) :=
  Offered p ops ∧
  (∃ t, Expands r ops (List.replicate n w) t ∧
    t.nonzero = anchor r.nonzero w ∧ (t.tag = 0 ∨ t.tag = tag w)) ∧
  ∀ other finish, Offered p other → Expands r other (List.replicate n w) finish →
    charge p ops ≤ charge p other

theorem schedule (pos : 0 < n) (fit : w ≤ 15) (start : fresh r w) (remember : 0 < r.nonzero)
    (hit : pick p r.nonzero w n = some ops) : Optimal p r w n ops := by
  obtain ⟨k,chosen,rfl⟩ := Option.map_eq_some_iff.mp hit
  have low : minimum r.nonzero w ≤ n := by unfold minimum;split <;> omega
  have hr := (radix_ok w).1
  obtain ⟨bound,_,_,active⟩ := legal hr low chosen
  refine ⟨(program_allowed pos bound p).mpr active,correct start fit pos bound,?_⟩
  intro other finish enabled expansion
  obtain ⟨_,_,letters,mix,min⟩ := summarize expansion pos remember start
  obtain ⟨_,unique,smaller⟩ := optimum hr mix min (letters.allows enabled)
  rw [chosen] at unique
  cases unique
  rw [program_price pos bound,letters.account]
  exact smaller

theorem exists_of_rival (pos : 0 < n) (start : fresh r w) (remember : 0 < r.nonzero)
    (enabled : Offered p ops) (run : Expands r ops (List.replicate n w) t) :
    ∃ out, pick p r.nonzero w n = some out := by
  obtain ⟨_,_,letters,mix,low⟩ := summarize run pos remember start
  obtain ⟨_,hit,_⟩ := optimum (radix_ok _).1 mix low (letters.allows enabled)
  exact ⟨_,by rw [pick,hit,Option.map_some]⟩

theorem wire_optimum (pos : 0 < n) (fit : w ≤ 15) (start : fresh r w) (remember : 0 < r.nonzero)
    (hit : pick p r.nonzero w n = some ops) (known : Known c p)
    {other : List Op} (valid : Expands r other (List.replicate n w) t) (live : Supported c other) :
    (encode c ops).length ≤ (encode c other).length := by
  have chosen := schedule pos fit start remember hit
  have on := (availability known).mpr live
  rw [charged known chosen.1,charged known on]
  exact chosen.2.2 _ _ on valid

end RCompress.Brotli.Run
