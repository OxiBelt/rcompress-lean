import RCompress.Pipeline.BrotliTape

namespace RCompress.Brotli.Rolling
open LZ Resume

def cross (s : Tape) (dict : Buffer) (d j n : Nat) : Tape :=
  let start := dict.size-j
  let head := dict.extract start (start+min j n)
  Tape.copy {s with out := s.out ++ head} d (n-j)

theorem graft (s : Tape) (dict : Buffer) (d j n : Nat) (fit : j ≤ d) :
    cross s dict d j n = s.graft dict (d-j) d n := by
  simp only [cross,Tape.graft,show d-(d-j) = j by omega,
    show dict.size+(d-j)-d = dict.size-j by omega,
    show n-min j n = n-j by omega]

theorem head_eq (dict : Buffer) (j n : Nat) :
    (dict.extract (dict.size-j) (dict.size-j+min j n)).toList = dictionaryHead dict j n := by
  simp [dictionaryHead,Array.toList_extract,List.extract_eq_take_drop]

theorem crossed {s : Tape} {w d j : Nat} {sent h : Bytes} {dict : Buffer}
    (ok : s.Staged w sent h) (valid : j ≤ dict.size) (room : d ≤ s.available+j) (n : Nat) :
    cross s dict d j n =
      s.append (dictionaryHead dict j n ++ scalar (h ++ dictionaryHead dict j n) d (n-j)) := by
  let head := dictionaryHead dict j n
  have same : cross s dict d j n = (s.append head).copy d (n-j) := by
    unfold cross Tape.append head
    rw [← head_eq,Array.toArray_toList]
  rw [same,← Tape.append_append]
  by_cases spill : j < n
  · apply (ok.append head).replay
    have count : head.length = j := (head_size dict valid n).trans (Nat.min_eq_left (by omega))
    simpa [Tape.available,Tape.append,count,Nat.add_assoc] using room
  · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ j),Tape.switch,Tape.serial,scalar,Tape.append_nil]

def access (e : Environment) (size : Nat) : Effect → Prop
  | .history v => v.distance ≤ min e.window size
  | .shared v j => v.distance = min e.window size+j ∧ j ≤ e.sources.lz.size
  | _ => True

variable {e : Environment} {n k : Nat} {v : Reference} {effect : Effect} {op : Instruction}

theorem allowed (found : checkCopy e n v k = some effect) : access e n effect := by
  simp only [checkCopy] at found
  split at found
  · contradiction
  split at found
  · split at found
    · split at found <;> cases found <;> simp only [access] <;> omega
    · contradiction
  · split at found
    · obtain ⟨_,_,sub⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp sub
      split at rest
      · cases rest;trivial
      · contradiction
    · contradiction

theorem permitted (found : prepare e n k op = some effect) :
    access e (n+op.literals.length) effect := by
  rw [prepare] at found;split at found
  · cases found;trivial
  · exact allowed found

def Bank.commit (e : Environment) (b : Bank) : Effect → Bank
  | .inserted => b
  | .history v =>
    {b with tape := b.tape.copy v.distance v.length, recent := b.recent.record v.tag v.distance}
  | .shared v j =>
    {b with tape := cross b.tape e.sources.lz v.distance j v.length, recent := b.recent.record v.tag v.distance}
  | .word xs => b.add xs

variable {b : Bank} {sent : Bytes} {h : History}

theorem Bank.Valid.room (ok : b.Valid (capacity e) sent h) :
    min e.window h.bytes.size ≤ b.tape.available := by
  have le := ok.1.available.1
  rw [Array.length_toList,capacity] at le
  omega

theorem Bank.Valid.commit (ok : b.Valid (capacity e) sent h)
    (enough : access e h.bytes.size effect) :
    (b.commit e effect).Valid (capacity e) sent (effect.commit e h) := by
  cases effect with
  | inserted => exact ok
  | word xs => exact ok.add _
  | history v =>
    have reach := Nat.le_trans enough ok.room
    refine ⟨?_,ok.2.1,congrArg (fun a : Recent => a.record v.tag v.distance) ok.2.2⟩
    simp only [Bank.commit,Effect.commit,ok.1.replay reach,appendCopy_list]
    exact ok.1.append _
  | shared v j =>
    have reach : v.distance ≤ b.tape.available+j := by
      rw [enough.1];exact Nat.add_le_add_right ok.room _
    refine ⟨?_,ok.2.1,congrArg (fun a : Recent => a.record v.tag v.distance) ok.2.2⟩
    simp only [Bank.commit,Effect.commit,crossed ok.1 enough.2 reach,dictionary_replay,List.append_assoc]
    exact ok.1.append _

theorem Bank.Valid.issue (ok : b.Valid (capacity e) sent h)
    (ready : prepare e b.size k op = some effect) :
    ((b.add op.literals).commit e effect).Valid (capacity e) sent
      (effect.commit e (h.put op.literals)) := by
  apply (ok.add _).commit
  rw [ok.size] at ready
  simpa [History.put] using permitted ready

end RCompress.Brotli.Rolling
