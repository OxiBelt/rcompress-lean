import RCompress.Formats.Brotli.FastPrefix

namespace RCompress.Brotli.Run.Collapse
open Wire

variable {r t : Repetition} {ops : List Op} {ws : List Nat} {s n : Nat} {c : Code}
  {xs rest : Bits}

theorem direct_count (program : Expands r ops ws t) (on : Supported (.single s) ops)
    (small : s < 16) : ops.length = ws.length := by
  induction program with
  | nil => rfl
  | @cons r t a ops ws _ _ _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp on
    have eq : s = a.symbol := head
    rw [List.length_cons,List.length_append,List.length_replicate,ih tail,Op.effect,extend,← eq,
      ite_eq_left small]
    exact Nat.add_comm _ _

theorem width_bound (limit : n ≤ 1128) (accepted : read n s xs = some (c,rest)) :
    value s ≤ 10 ∧ (payload s).length ≤ 8 := by
  rw [read] at accepted
  split at accepted
  next =>
    dsimp only at accepted
    split at accepted
    next feasible =>
      constructor
      · by_cases low : value s ≤ 10
        · exact low
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 11 ≤ value s by omega)
        omega
      · rw [payload];split <;> first | exact Nat.le_of_eq eight | exact Nat.zero_le _
    next => contradiction
  next => contradiction

theorem work (run : Expands {} ops ws t) (on : Supported (.single s) ops)
    (built : complete 15 ws = some c) :
    ops.length = (if s = 16 then 4 else 2^s) ∧
    (encode (.single s) ops).length = (if s = 16 then 8 else 0) := by
  obtain ⟨_,hi,rfl⟩ := count run on built
  rw [exact_payload run on hi,payload]
  split
  next special =>
    subst s
    have shape : (flat (value 16)).length = 256 := by rw [flat,List.length_replicate];rfl
    have w := initial run on (by omega)
    rw [shape] at w
    have e := congrArg List.length (w.unique (by decide))
    rw [List.length_map] at e
    exact ⟨e.symm.trans (by decide +kernel),eight⟩
  next ordinary =>
    have low : s < 16 := by omega
    rw [direct_count run on low,flat,List.length_replicate,value,ite_eq_left low]
    exact ⟨rfl,rfl⟩

/-- An upper bound on the commands saved on a successful description.
    At most eight following bits determine acceptance and consumption.
    The original reader returns a full tree, the shortcut a direct field. -/
theorem saved (limit : n ≤ 1128) (readable : (finish n (.single s)).run xs = some (c,rest)) :
    ∃ ops ws t, Expands {} ops ws t ∧ Supported (.single s) ops ∧
      xs = encode (.single s) ops ++ rest ∧ ws.length ≤ 1024 ∧
      ops.length = (if s = 16 then 4 else ws.length) ∧
      (encode (.single s) ops).length ≤ 8 := by
  obtain ⟨small,_⟩ := width_bound limit (fast_valid readable)
  rw [finish,Grammar.run_bind] at readable
  obtain ⟨⟨ws,tail⟩,letters,done⟩ := Option.bind_eq_some_iff.mp readable
  obtain ⟨built,rfl⟩ := require done
  obtain ⟨_,ops,t,run,on,eq⟩ := inverse letters
  obtain ⟨length,bits⟩ := work run on built
  obtain ⟨_,hi,rfl⟩ := count run on built
  refine ⟨_,_,_,run,on,eq,?_,?_,by rw [bits];split <;> decide⟩
  · rw [flat,List.length_replicate]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) small
  · by_cases special : s = 16
    · simp [length,special]
    · simp [length,special,flat,value,show s < 16 by omega]

end RCompress.Brotli.Run.Collapse
