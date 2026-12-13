import RCompress.Algorithms.Demand.FetchBank

namespace RCompress.LZ.Demand.Bank

variable {α σ : Type} {f : Bytes → α} {op : Updates α} {mode : Restore α}
    {bank : Bank α σ} {h x : Bytes} {p : Limits} {t : Token}
    {i j : Nat} {c : σ}

theorem atCut (rule : Preserves op f) (ok : mode.Valid f) (step : Step p h t x)
    (lo : h.length < i) (hi : i ≤ h.length+x.length)
    (inputs : ∀ j ∈ (atPos h.length t i).needs mode.width, bank.read c j = f (h.take j)) :
    bank.read (bank.store mode op c (atPos h.length t i)) i = f ((h++x).take i) := by
  have e : finish (atPos h.length t i) = i := Nat.add_sub_of_le (Nat.le_of_lt lo)
  have enough : i - h.length ≤ t.size := by rw [step.size] at hi;omega
  rw [store,e,bank.writes,List.take_append,List.take_of_length_le (Nat.le_of_lt lo)]
  exact rule.fewer ok step (by omega) enough _ inputs

theorem apart (step : Step p h t x)
    (span : p.window+max 1 p.maxLength ≤ bank.retain)
    (lo : h.length < i) (hi : i ≤ h.length+x.length)
    (low : h.length-p.window ≤ j) (high : j ≤ h.length+x.length) (ne : j ≠ i)
    (mode : Restore α) (op : Updates α) :
    bank.read (bank.store mode op c (atPos h.length t i)) j = bank.read c j := by
  have e : finish (atPos h.length t i) = i := Nat.add_sub_of_le (Nat.le_of_lt lo)
  have limit := step.bounded
  rw [store,e,bank.keeps _ _ _ _ ne (by omega) (by omega)]

theorem update (rule : Preserves op f) (ok : mode.Valid f) (step : Step p h t x)
    (span : p.window+max 1 p.maxLength ≤ bank.retain)
    {cuts : List Nat} (positions : ∀ i ∈ cuts, h.length < i ∧ i ≤ h.length+x.length)
    (inputs : ∀ i ∈ cuts, ∀ j ∈ (atPos h.length t i).needs mode.width,
      bank.read c j = f (h.take j))
    (low : h.length-p.window ≤ j) (high : j ≤ h.length+x.length)
    (has : j ∈ cuts ∨ bank.read c j = f ((h++x).take j)) :
    bank.read (bank.exec mode op (cuts.map (atPos h.length t)) c) j = f ((h++x).take j) := by
  induction cuts generalizing c with
  | nil => exact has.resolve_left (List.not_mem_nil)
  | cons i cuts ih =>
    obtain ⟨lo,hi⟩ := positions i List.mem_cons_self
    rw [List.map_cons,exec,List.foldl_cons]
    apply ih (c := bank.store mode op c (atPos h.length t i))
      (fun i mem => positions i (List.mem_cons_of_mem _ mem))
    · intro u member v src
      obtain ⟨a,b⟩ := step.address (n := u-h.length) src
      rw [apart step span lo hi a (by omega) (by omega)]
      exact inputs u (List.mem_cons_of_mem _ member) v src
    · by_cases equal : j = i
      · subst j;exact .inr (atCut rule ok step lo hi (inputs _ List.mem_cons_self))
      · rw [apart step span lo hi low high equal]
        simpa only [List.mem_cons,equal,false_or] using has

end RCompress.LZ.Demand.Bank
