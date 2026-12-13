import RCompress.Algorithms.Demand.ForwardFold

namespace RCompress.LZ.Demand.Bank

variable {α σ : Type} {bank : Bank α σ} {f : Bytes → α} {op : Updates α}
    {m : Restore α} {p : Limits} {h x : Bytes} {t : Token} {s : Script} {c : σ}

/-- Input is one token's cuts already sorted from earliest to latest. -/
def consume (bank : Bank α σ) (op : Updates α) (m : Restore α) (c : σ) (jobs : List Query) :=
  match jobs with
  | [] => c
  | q::_ =>
    let key := source q.base q.token
    bank.applyAll op m key (bank.read c key) c jobs

theorem sameKey (bank : Bank α σ) (op : Updates α) (m : Restore α)
    (c : σ) (b : Nat) (t : Token) (cuts : List Nat) :
    bank.consume op m c (cuts.map (atPos b t)) =
      bank.applyAll op m (source b t) (bank.read c (source b t)) c (cuts.map (atPos b t)) := by
  cases cuts <;> rfl

theorem prepared (law : Preserves op f) (ok : m.Valid f) (step : Step p h t x)
    (room : Room p) (pays : p.window ≤ bank.retain) (target : Within p (h.length+x.length) s.need)
    (ready : bank.Agrees f h (advance m.width h.length t s).need c) :
    bank.Agrees f (h++x) s.need (bank.consume op m c (localJobs h.length t s).reverse) := by
  intro j mem
  have pair := target j mem
  rw [localJobs,← List.map_reverse,sameKey]
  refine forward law ok step room pays (ascending ..) ?_ ?_ pair.1 pair.2 ?_
  · intro i hit
    obtain ⟨old,gt⟩ := (partition _ _ i).2.mp (List.mem_reverse.mp hit)
    exact ⟨gt,target _ old⟩
  · intro i hit a use
    obtain ⟨old,gt⟩ := (partition _ _ i).2.mp (List.mem_reverse.mp hit)
    have e := ready a (grows.mpr (.inr ⟨_,old,gt,use⟩))
    rw [access]
    split
    next eq => rwa [← eq]
    next => exact e
  · by_cases lo : h.length < j
    · exact .inl (List.mem_reverse.mpr ((partition _ _ _).2.mpr ⟨mem,lo⟩))
    · have past := Nat.le_of_not_gt lo
      right
      rw [List.take_append_of_le_length past]
      exact ready j (grows.mpr (.inl ⟨mem,past⟩))

end RCompress.LZ.Demand.Bank
