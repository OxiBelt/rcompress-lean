import RCompress.Algorithms.Demand.ForwardCuts

namespace RCompress.LZ.Demand.Bank

variable {α σ : Type} {f : Bytes → α} {op : Updates α} {m : Restore α}
    {bank : Bank α σ} {h x : Bytes} {p : Limits} {t : Token} {s : Script}
    {key i j : Nat} {v : α} {c : σ}

def access (bank : Bank α σ) (key : Nat) (v : α) (c : σ) (i : Nat) :=
  if i = key then v else bank.read c i

def put (bank : Bank α σ) (op : Updates α) (m : Restore α) (key : Nat) (v : α) (c : σ)
    (q : Query) :=
  bank.save c (finish q) (q.evaluate op m (bank.access key v c))

def applyAll (bank : Bank α σ) (op : Updates α) (m : Restore α) (key : Nat) (v : α)
    (c : σ) (jobs : List Query) :=
  jobs.foldl (bank.put op m key v) c

theorem saves (law : Preserves op f) (ok : m.Valid f) (step : Step p h t x)
    (lo : h.length < i) (hi : i ≤ h.length+x.length)
    (hit : ∀ u ∈ (atPos h.length t i).needs m.width, bank.access key v c u = f (h.take u)) :
    bank.read (bank.put op m key v c (atPos h.length t i)) i = f ((h++x).take i) := by
  have e : finish (atPos h.length t i) = i := Nat.add_sub_of_le (Nat.le_of_lt lo)
  rw [put,e,bank.writes,List.take_append,List.take_of_length_le (Nat.le_of_lt lo)]
  exact law.fewer ok step (by omega) (by rw [step.size] at hi;omega) _ hit

theorem untouched (step : Step p h t x) (pays : p.window ≤ bank.retain)
    (room : Room p) (past : h.length < i) (order : i < j) (fit : j ≤ h.length+x.length)
    {a : Nat} (used : a ∈ (atPos h.length t j).needs m.width) :
    let k := source h.length t
    bank.access k v (bank.put op m k v c (atPos h.length t i)) a = bank.access k v c a := by
  have e : finish (atPos h.length t i) = i := Nat.add_sub_of_le (Nat.le_of_lt past)
  simp only [access,put,e]
  split
  next => rfl
  next ne =>
    have keep := safeEarlier step room past order fit used ne
    have high := (step.address (n := j-h.length) used).2
    rw [bank.keeps _ _ _ _ (by omega) (by omega) (by omega)]

theorem forward (law : Preserves op f) (ok : m.Valid f) (step : Step p h t x)
    (room : Room p) (pays : p.window ≤ bank.retain)
    {cuts : List Nat} (order : cuts.Pairwise (· < ·))
    (pos : ∀ i ∈ cuts, h.length < i ∧ h.length+x.length-p.window ≤ i ∧ i ≤ h.length+x.length)
    (inputs : ∀ i ∈ cuts, ∀ a ∈ (atPos h.length t i).needs m.width,
      bank.access (source h.length t) v c a = f (h.take a))
    (lo : h.length+x.length-p.window ≤ j) (hi : j ≤ h.length+x.length)
    (has : j ∈ cuts ∨ bank.read c j = f ((h++x).take j)) :
    bank.read (bank.applyAll op m (source h.length t) v c (cuts.map (atPos h.length t))) j =
      f ((h++x).take j) := by
  induction cuts generalizing c with
  | nil => exact has.resolve_left List.not_mem_nil
  | cons i is ih =>
    obtain ⟨lower,a,b⟩ := pos i List.mem_cons_self
    obtain ⟨earlier,rest⟩ := List.pairwise_cons.mp order
    apply ih (c := bank.put op m (source h.length t) v c (atPos h.length t i))
      rest (fun _ mem => pos _ (List.mem_cons_of_mem _ mem))
    · intro u mem j src
      have pair := pos u (List.mem_cons_of_mem _ mem)
      rw [untouched step pays room lower (earlier _ mem) pair.2.2 src]
      exact inputs u (List.mem_cons_of_mem _ mem) j src
    · by_cases same : j = i
      · subst j
        exact .inr (saves law ok step lower b (inputs _ List.mem_cons_self))
      · have e : finish (atPos h.length t i) = i := Nat.add_sub_of_le (Nat.le_of_lt lower)
        rw [put,e,bank.keeps _ _ _ _ same (by omega) (by omega)]
        simpa only [List.mem_cons,same,false_or] using has

end RCompress.LZ.Demand.Bank
