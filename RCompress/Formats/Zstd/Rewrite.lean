import RCompress.Algorithms.RepeatDP
import RCompress.Formats.Zstd.Sequences

namespace RCompress.Zstd

/-- Decode only the dependencies between offsets, without reading the
    byte history. Soundness for actual sequences assumes a valid input. -/
def requests (r : Repeats) : List Sequence → Option (List Request × Repeats)
  | [] => some ([],r)
  | q :: qs => do
    let s ← resolve r q.literals q.offset
    let (ds,t) ← requests s qs
    return (⟨q.literals,s.first⟩ :: ds,t)

def retag (qs : List Sequence) (vs : List Nat) :=
  List.zipWith (fun q v => {q with offset := v}) qs vs

variable {r s t : Repeats} {h pool out : Bytes} {c : Context}
  {qs : List Sequence} {ds : List Request} {vs : List Nat}

theorem Executes.erase (ok : Executes c r h pool qs out t) :
    ∃ ds, requests r qs = some (ds,t) ∧ Realizes r ds (qs.map Sequence.offset) t := by
  induction ok with
  | last => exact ⟨[],rfl,.nil _⟩
  | @next _ _ _ _ q _ _ _ s _ _ _ step _ _ _ _ ih =>
    obtain ⟨ds, eq, path⟩ := ih
    exact ⟨⟨q.literals, s.first⟩ :: ds, by simp [requests, resolve_iff.mpr step, eq], .cons step rfl path⟩

theorem Executes.retag (ok : Executes c r h pool qs out t)
    (trace : requests r qs = some (ds,t)) {r' t' : Repeats}
    (alt : Realizes r' ds vs t') : Executes c r' h pool (Zstd.retag qs vs) out t' := by
  induction ok generalizing r' t' ds vs with
  | last =>
    simp [requests] at trace
    obtain ⟨rfl, _⟩ := trace
    cases alt
    exact .last ..
  | next size len step allowed n copy tail ih =>
    obtain ⟨_, eq, _⟩ := tail.erase
    simp [requests, resolve_iff.mpr step, eq] at trace
    subst ds
    cases alt with
    | cons trans offset rest =>
      exact .next size len trans (offset ▸ allowed) n (offset ▸ copy) (ih eq rest)

def reprice (price : Nat → Nat) (r : Repeats) (qs : List Sequence) :
    Option (List Sequence) := do
  let (ds,t) ← requests r qs
  let label ← DP.select (DP.run price r ds).labels t
  return retag qs label.rev.reverse

theorem offsets_retag (qs : List Sequence) (vs : List Nat) (len : vs.length = qs.length) :
    (retag qs vs).map Sequence.offset = vs := by
  induction qs generalizing vs with
  | nil => cases vs <;> simp_all [retag]
  | cons q qs ih =>
    cases vs with
    | nil => simp at len
    | cons v vs => exact congrArg (v :: ·) (ih vs (Nat.succ.inj len))

theorem reprice_spec (ok : Executes c r h pool qs out t) (price : Nat → Nat) :
    ∃ ds alt, requests r qs = some (ds,t) ∧ reprice price r qs = some alt ∧
      Executes c r h pool alt out t ∧
      ∀ vs, Realizes r ds vs t →
        ((alt.map Sequence.offset).map price).sum ≤ (vs.map price).sum := by
  obtain ⟨ds, trace, path⟩ := ok.erase
  obtain ⟨x, mem, state, _⟩ := DP.run_cover path price
  obtain ⟨y, got, _⟩ := DP.select_cover mem
  rw [state] at got
  obtain ⟨member, last⟩ := DP.select_mem got
  obtain ⟨ry, cost⟩ := DP.run_valid member
  rw [last] at ry
  refine ⟨ds, retag qs y.rev.reverse, trace, by simp [reprice, trace, got],
    ok.retag trace ry, ?_⟩
  intro vs candidate
  have len : y.rev.reverse.length = qs.length := by
    rw [ry.length, ← path.length, List.length_map]
  rw [offsets_retag _ _ len, ← cost]
  obtain ⟨z, mz, endState, cz⟩ := DP.run_cover candidate price
  obtain ⟨y', got', cy⟩ := DP.select_cover mz
  rw [endState, got] at got'
  cases got'
  exact Nat.le_trans cy cz

end RCompress.Zstd
