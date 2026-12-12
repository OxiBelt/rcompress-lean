import RCompress.Formats.Brotli.Resume.Finish

/-!
Separate validation from mutation of the output array. A successful
plan has an exact output count and a history update, with no reference
to the old output buffer. The same plan works for every byte history
of the given size once its instruction has been parsed.
-/
namespace RCompress.Brotli.Resume
open LZ

inductive Effect where
  | inserted
  | history (v : Reference)
  | shared (v : Reference) (offset : Nat)
  | word (xs : Bytes)

def Effect.length : Effect → Nat
  | .inserted => 0
  | .history v | .shared v _ => v.length
  | .word xs => xs.length

def Effect.commit (e : Environment) (h : History) : Effect → History
  | .inserted => h
  | .history v => ⟨appendCopy h.bytes v.distance v.length,h.recent.record v.tag v.distance⟩
  | .shared v i =>
    ⟨fromDictionary e.sources.lz h.bytes v.distance i v.length,h.recent.record v.tag v.distance⟩
  | .word xs => h.put xs

def checkCopy (e : Environment) (size : Nat) (v : Reference) (k : Nat) : Option Effect := do
  let m := min e.window size
  if v.distance = 0 then none
  else if v.distance ≤ m + e.sources.lz.size then
    if v.length ≤ k then
      if v.distance ≤ m then some (.history v) else some (.shared v (v.distance-m))
    else none
  else if 4 ≤ v.length ∧ v.length ≤ 31 then
    let dicts ← e.sources.order v.context
    let word ← lookup v.length dicts (v.distance-m-e.sources.lz.size-1)
    if word.length ≤ k then some (.word word) else none
  else none

def prepare (e : Environment) (size k : Nat) (op : Instruction) :=
  match op.reference with
  | none => some Effect.inserted
  | some v => checkCopy e (size+op.literals.length) v (k-op.literals.length)

theorem refine_copy (e : Environment) (h : History) (v : Reference) (k : Nat) :
    (checkCopy e h.bytes.size v k).map (Effect.commit e h) = copy e h v k := by
  simp only [checkCopy,copy,History.available]
  split
  · rfl
  split
  · split
    · by_cases localCopy : v.distance ≤ min e.window h.bytes.size <;>
        simp [localCopy,Effect.commit]
    · rfl
  split
  · cases e.sources.order v.context with
    | none => rfl
    | some ds =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases lookup v.length ds (v.distance-min e.window h.bytes.size-e.sources.lz.size-1) with
      | none => rfl
      | some xs =>
        simp only [Option.bind_some]
        split <;> rfl
  · rfl

theorem refine_issue (e : Environment) (h : History) (op : Instruction) (k : Nat) :
    (prepare e h.bytes.size k op).map (Effect.commit e (h.put op.literals)) = issue e h k op := by
  have size : (h.put op.literals).bytes.size = h.bytes.size+op.literals.length := by simp [History.put]
  simp only [prepare,issue]
  cases op.reference with
  | none => rfl
  | some v =>
    dsimp only
    rw [← size,refine_copy]

variable {e : Environment} {effect : Effect} {op : Instruction} {k n : Nat}

theorem check_bounds {v : Reference} (got : checkCopy e n v k = some effect) :
    effect.length ≤ k ∧ (∀ w j, effect = .shared w j → j ≤ e.sources.lz.size) := by
  simp only [checkCopy] at got
  split at got
  next => contradiction
  split at got
  next lz =>
    split at got
    next room =>
      split at got
      next => cases got;exact ⟨room,by simp⟩
      next =>
        cases got
        refine ⟨room,?_⟩
        intro w j eq
        cases eq
        omega
    next => contradiction
  next =>
    split at got
    next =>
      obtain ⟨_,_,sub⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp sub
      split at tail
      next limit => cases tail;exact ⟨limit,by simp⟩
      next => contradiction
    next => contradiction

theorem commit_size (h : History) (got : prepare e h.bytes.size k op = some effect) :
    (Effect.commit e (h.put op.literals) effect).bytes.size =
      h.bytes.size + (op.literals.length + effect.length) := by
  have bound : ∀ w j, effect = .shared w j → j ≤ e.sources.lz.size := by
    unfold prepare at got
    split at got
    · cases got;simp
    · exact (check_bounds got).2
  cases effect with
  | inserted | history | word =>
    simp [Effect.commit,Effect.length,History.put,appendCopy_size,Nat.add_assoc]
  | shared v j =>
    have enough := bound v j rfl
    have eq := congrArg List.length
      (dictionary_replay e.sources.lz (h.put op.literals).bytes v.distance j v.length)
    simp only [List.length_append,head_size _ enough,Array.length_toList,scalar_length] at eq
    have len : (h.put op.literals).bytes.size = h.bytes.size + op.literals.length := by
      simp [History.put]
    simp only [Effect.commit,Effect.length]
    omega

end RCompress.Brotli.Resume
