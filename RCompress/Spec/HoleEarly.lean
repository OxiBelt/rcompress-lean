import RCompress.Cost.SymbolPremium

namespace RCompress.Brotli.Write.Hole
open PrefixCode Run Wire

def Early (ws : List Nat) := ∃ i ∈ ws, 0 < i ∧ i ≤ 2

variable {ws es : List Nat} {s i : Nat} {r t : Repetition} {ops : List Op} {a : Alphabet}

theorem literal_needed (ok : Expands r ops ws t) (live : i ∈ ws) (positive : 0 < i)
    (new : i ≠ r.nonzero) : i ∈ ops.map Op.symbol := by
  induction ok with
  | nil => contradiction
  | @cons r t a ops tail valid _ rest ih =>
    rw [List.map_cons,List.mem_cons]
    by_cases here : i = a.symbol
    · exact .inl here
    have gone : i ≠ (a.effect r).width := by
      simp only [Op.effect,extend]
      split
      · exact here
      · split
        · exact new
        · exact Nat.ne_of_gt positive
    have later : i ∈ tail := (List.mem_append.mp live).resolve_left (fun m =>
      gone (List.eq_of_mem_replicate m))
    have fresh : i ≠ (a.effect r).next.nonzero := by
      simp only [Op.effect,extend]
      split
      · simp only;split <;> assumption
      · exact new
    exact .inr (ih later fresh)

theorem leading (ok : Expands {} ops ws t) (low : Early ws) (skip : s ∈ Aux.skips)
    (built : complete 5 (placeLengths (List.replicate s 0 ++ es)) = some (.regular a))
    (on : Supported (.regular a) ops) : s = 0 := by
  obtain ⟨i,m,positive,small⟩ := low
  obtain ⟨cmd,hit,rfl⟩ := List.mem_map.mp (literal_needed ok m positive (by change i ≠ 8;omega))
  obtain ⟨_,_,eq⟩ := complete_inv built
  cases eq
  have first := (has_field (s := s) (es := es) (d := cmd.symbol) (on _ hit) (by omega)).1
  simp [Aux.skips] at skip
  rcases (show cmd.symbol = 1 ∨ cmd.symbol = 2 by omega) with h|h <;> rw [h] at first
  · change s ≤ 0 at first;omega
  · change s ≤ 1 at first;omega

theorem large (absent : ¬Early ws) (live : covered ws) (full : mass 15 ws = 32768) :
    18 ≤ bill ws events ∧ 8 ≤ ws.length := by
  have bound (i : Nat) (seen : i ∈ ws) : i = 0 ∨ 3 ≤ i := by
    by_cases hi : 3 ≤ i
    · exact .inr hi
    · exact .inl (by by_cases zero : i = 0;exact zero;exact False.elim (absent ⟨i,seen,by omega,by omega⟩))
  have cost : mass 15 ws ≤ 4096*ws.length := by
    clear live full absent
    induction ws with
    | nil => decide
    | cons d ds ih =>
      obtain ⟨pos,tail⟩ := List.forall_mem_cons.mp bound
      have price : Brotli.cost 15 d ≤ 4096 := by
        rw [Brotli.cost]
        split
        · decide
        · exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 15-d ≤ 12 by omega)
      change Brotli.cost 15 d + mass 15 ds ≤ _
      rw [List.length_cons];have := ih tail;omega
  have le i (m : i ∈ events) : 3 ≤ width ws i := by
    have pos := live i m
    exact (bound _ (List.mem_of_getElem? (width_spec pos).1)).resolve_left (Nat.ne_of_gt pos)
  exact ⟨(lower live full).2.2.2 le,by omega⟩

end RCompress.Brotli.Write.Hole
