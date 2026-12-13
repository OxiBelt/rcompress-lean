import RCompress.Formats.Zstd.FSE.LiveTable

namespace RCompress.Zstd.FSE.Compact
open Wire

/-- Count continuation groups in tail position. -/
def skip (extra : Nat) : Nat → Reader Nat
  | 0, _ => none
  | fuel+1, bs => do
    let (n,r) ← readLow 2 bs
    if n < 3 then return (extra+n,r)
    else skip (extra+3) fuel r

theorem skip_eq (fuel extra : Nat) (bs : Bits) :
    skip extra fuel bs =
      (getZeros fuel bs).map (fun (v,r) => (extra+v,r)) := by
  induction fuel generalizing extra bs with
  | zero => rfl
  | succ fuel ih =>
    rw [skip,getZeros]
    cases readLow 2 bs with
    | none => rfl
    | some pair =>
      obtain ⟨x,r⟩ := pair
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      split
      · rfl
      rw [ih];cases getZeros fuel r with
      | none => rfl
      | some z => cases z;simp [Nat.add_assoc]

theorem skip_zero (fuel : Nat) (bs : Bits) : skip 0 fuel bs = getZeros fuel bs := by
  rw [skip_eq]
  cases getZeros fuel bs with
  | none => rfl
  | some pair => cases pair;simp

/-- The position credit changes by the whole skipped span. No dense
    zero-frequency list or recursive post-check is needed. -/
def scan (mass start : Nat) (rev : Entries) (slots : Nat) (bs : Bits) :
    Option (Entries × Bits) := do
  if mass = 0 then return (rev.reverse,bs)
  if slots = 0 then none else
    let (x,r) ← getBound (mass+1) bs
    if x = 1 then
      let (z,t) ← skip 0 slots r
      if z < slots then scan mass (start+(z+1)) rev (slots-(z+1)) t else none
    else
      scan (mass-(frequency x).natAbs) (start+1) ((start,frequency x)::rev) (slots-1) r
termination_by slots
decreasing_by all_goals omega

variable {mass slots start : Nat} {rev live : Entries} {bs rest : Bits} {ps : Distribution}

theorem sound (hit : scan mass start rev slots bs = some (live,rest)) :
    ∃ ps word, ps.length ≤ slots ∧ Counts mass ps word ∧
      bs = word++rest ∧ live = rev.reverse ++ entries start ps := by
  induction slots using Nat.strongRecOn generalizing mass start rev bs with
  | ind slots ih =>
    rw [scan] at hit
    split at hit
    next done =>
      subst mass;cases hit;exact ⟨[],[],Nat.zero_le _,.done,rfl,(List.append_nil _).symm⟩
    next nonzero =>
      split at hit
      · contradiction
      next available =>
        obtain ⟨⟨x,r⟩,head,more⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨a,first,rfl⟩ := (getBound_exact (Nat.zero_lt_succ _) ..).mp head
        dsimp only at more
        split at more
        next isZero =>
          subst x
          obtain ⟨⟨z,t⟩,len,tail⟩ := Option.bind_eq_some_iff.mp more
          rw [skip_zero] at len
          obtain ⟨b,flags,rfl⟩ := zeros_sound len
          dsimp only at tail;split at tail
          next fits =>
            obtain ⟨qs,c,short,run,rfl,eq⟩ := ih _ (by omega) tail
            refine ⟨_,_,?_,.skip (Nat.pos_of_ne_zero nonzero) first flags run,?_,?_⟩
            · rw [List.length_append,List.length_replicate];omega
            · simp only [List.append_assoc]
            · rw [gaps];exact eq
          next => contradiction
        next active =>
          obtain ⟨qs,c,short,run,rfl,eq⟩ := ih _ (by omega) more
          have pos := Nat.pos_of_ne_zero nonzero
          have used := (frequency_bound _ _ pos first.1 active).1
          have nz : frequency x ≠ 0 := by intro e;rw [e] at used;contradiction
          refine ⟨_,_,?_,.nonzero pos active first run,(List.append_assoc ..).symm,?_⟩
          · rw [List.length_cons];omega
          · rw [entries,ite_eq_right nz,eq,List.reverse_cons,List.append_assoc];rfl

end RCompress.Zstd.FSE.Compact
