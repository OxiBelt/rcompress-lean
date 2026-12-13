import RCompress.Algorithms.Demand.Batches

namespace RCompress.LZ.Demand.Bank

variable {α σ : Type} {bank : Bank α σ} {f : Bytes → α} {op : Updates α}
    {mode : Restore α} {p : Limits} {h x : Bytes} {t : Token} {s : Script} {c : σ}

def values (bank : Bank α σ) (op : Updates α) (m : Restore α) (qs : List Query) (c : σ) :=
  qs.map fun q => (finish q,q.evaluate op m (bank.read c))

def commit (bank : Bank α σ) (pairs : List (Nat × α)) (c : σ) :=
  pairs.foldl (fun z item => bank.save z item.1 item.2) c

def batch (bank : Bank α σ) (op : Updates α) (m : Restore α) (c : σ) (qs : List Query) :=
  bank.commit (bank.values op m qs c) c

theorem committed {top i : Nat} {pairs : List (Nat × α)} (meaning : Nat → α)
    (here : top-bank.retain ≤ i ∧ i ≤ top)
    (valid : ∀ j x, (j,x) ∈ pairs → top-bank.retain ≤ j ∧ j ≤ top ∧ x = meaning j)
    (has : bank.read c i = meaning i ∨ ∃ x, (i,x) ∈ pairs) :
    bank.read (bank.commit pairs c) i = meaning i := by
  induction pairs generalizing c with
  | nil =>
    simpa only [commit,List.foldl_nil] using has.resolve_right (by simp)
  | cons z xs ih =>
    obtain ⟨j,x⟩ := z
    obtain ⟨lo,hi,eq⟩ := valid _ _ List.mem_cons_self
    apply ih (c := bank.save c j x) (fun a b mem => valid a b (List.mem_cons_of_mem _ mem))
    by_cases same : i = j
    · subst j;left;rw [bank.writes,eq]
    · rw [bank.keeps _ _ _ _ same (by omega) (by omega)]
      simpa only [List.mem_cons,Prod.mk.injEq,same,false_and,false_or] using has

def localJobs (b : Nat) (t : Token) (s : Script) :=
  (carve b s.need).2.map (atPos b t)

theorem exactBatch (rule : Preserves op f) (ok : mode.Valid f) (step : Step p h t x)
    (room : p.window ≤ bank.retain) (target : Within p (h.length+x.length) s.need)
    (ready : bank.Agrees f h (advance mode.width h.length t s).need c) :
    bank.Agrees f (h++x) s.need (bank.batch op mode c (localJobs h.length t s)) := by
  intro i mem
  have here := target i mem
  apply committed (top := h.length+x.length) (fun i => f ((h++x).take i)) (by omega)
  · intro j y pair
    obtain ⟨q,source,hit⟩ := List.mem_map.mp pair
    obtain ⟨z,cut,rfl⟩ := List.mem_map.mp source
    obtain ⟨member,gt⟩ := (partition _ _ _).2.mp cut
    have bounds := target z member
    have e : finish (atPos h.length t z) = z := Nat.add_sub_of_le (Nat.le_of_lt gt)
    simp only [e,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl⟩ := hit
    refine ⟨by omega,bounds.2,?_⟩
    rw [List.take_append,List.take_of_length_le (Nat.le_of_lt gt)]
    exact rule.fewer ok step (by omega) (by rw [step.size] at bounds;omega) _
      (fun k dep => ready _ (grows.mpr (.inr ⟨_,member,gt,dep⟩)))
  · by_cases lo : i ≤ h.length
    · left
      rw [List.take_append_of_le_length lo]
      exact ready i (grows.mpr (.inl ⟨mem,lo⟩))
    · have cut := (partition h.length s.need i).2.mpr ⟨mem,by omega⟩
      have e : finish (atPos h.length t i) = i := Nat.add_sub_of_le (by omega : h.length ≤ i)
      right
      refine ⟨(atPos h.length t i).evaluate op mode (bank.read c),?_⟩
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,cut,rfl⟩,Prod.ext e rfl⟩

end RCompress.LZ.Demand.Bank
