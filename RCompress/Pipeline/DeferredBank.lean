import RCompress.Pipeline.GuardRefresh
import RCompress.Pipeline.PeriodicEffect

namespace RCompress.Brotli.Rolling
open LZ Resume

/-- Called after any pending output and new insertion have been
    drained and the entire effect delivered by independent reads. -/
def Bank.seal (b : Bank) (e : Environment) (effect : Effect) : Bank :=
  let w := capacity e
  let s := b.tape.base
  let out := match effect with
    | .inserted => s
    | .word xs => s.bulk w xs.toArray
    | .history v => guarded s #[] w v.distance v.length
    | .shared v _ => guarded s e.sources.lz w v.distance v.length
  ⟨⟨out,#[]⟩,b.delivered+effect.length,update b.recent effect⟩

variable {e : Environment} {b : Bank} {sent : Bytes} {h : History} {effect : Effect}

theorem generatedBytes (ok : b.Valid (capacity e) sent h) (room : access e h.bytes.size effect)
    (pos : positive effect) :
    (effect.commit e h).bytes.toList = h.bytes.toList ++ (generate e b effect).bytes ∧
      (effect.commit e h).recent = update b.recent effect := by
  have made := ok.commit room
  rw [ok.cycle room pos] at made
  have bytes := made.1.2
  have prev := ok.1.2
  simp only [Bank.add,Tape.out_append,← List.append_assoc,← prev] at bytes
  exact ⟨bytes,made.2.2.symm⟩

theorem closed (ok : b.Valid (capacity e) sent h) (empty : b.tape.out = #[]) :
    h.bytes.toList = sent ∧ b.tape.base.used = min (capacity e) h.bytes.size := by
  have same := ok.1.2
  simp [empty] at same
  have n := ok.1.size.2.1
  rw [← same,Array.length_toList] at n
  exact ⟨same,n⟩

theorem filled (ok : b.Valid (capacity e) sent h) (empty : b.tape.out = #[])
    (window : 2 ≤ e.window) (room : access e h.bytes.size effect) (pos : positive effect) :
    (b.seal e effect).tape.base.Growing (capacity e) (sent++(generate e b effect).bytes) := by
  have prev := ok.1.1
  have width : 0 < capacity e := by unfold capacity;omega
  obtain ⟨eq,used⟩ := closed ok empty
  have len := congrArg List.length eq
  rw [Array.length_toList] at len
  have seen := prev.1.used
  have cap : capacity e = e.window := Nat.max_eq_right window
  cases effect with
  | inserted => simpa [Bank.seal,generate,Source.bytes,Source.slice,Source.size]
  | word xs =>
    simpa [Bank.seal,generate,Source.bytes,Source.slice,Source.size] using prev.bulk xs.toArray
  | history v =>
    have enough : v.distance ≤ min (capacity e) sent.length := by rw [cap,← len];exact room
    have equal : freeze b.tape.base #[] v.distance = localView b.tape v.distance := by
      simp [freeze,localView,← empty,Nat.sub_eq_zero_of_le (show v.distance ≤ b.tape.base.used by omega),
        Nat.min_eq_left (show v.distance ≤ b.tape.base.used by omega)]
    have done := guarded_ok prev width (d := v.distance) (dict := #[]) pos (by simp;omega) v.length
    rw [equal] at done;exact done
  | shared v j =>
    have offset := room.1
    have fit := room.2
    rw [← cap] at offset
    have equal : freeze b.tape.base e.sources.lz v.distance =
        sharedView b.tape e.sources.lz v.distance j := by
      have delta : v.distance-b.tape.base.used = j := by omega
      have low : min v.distance b.tape.base.used = v.distance-j := by omega
      rw [freeze,sharedView,delta,low,← empty]
    have done := guarded_ok prev width (d := v.distance) (dict := e.sources.lz) pos (by omega) v.length
    rw [equal] at done;exact done

theorem Bank.Valid.seal (ok : b.Valid (capacity e) sent h) (empty : b.tape.out = #[])
    (window : 2 ≤ e.window) (room : access e h.bytes.size effect) (pos : positive effect) :
    (b.seal e effect).Valid (capacity e) (sent++(generate e b effect).bytes) (effect.commit e h) := by
  have both := generatedBytes ok room pos
  exact ⟨⟨filled ok empty window room pos,by simp [both.1,(closed ok empty).1,Bank.seal]⟩,
    by simp [Bank.seal,ok.2.1,Source.exactSize,generated],by simp [Bank.seal,both.2,ok.2.2]⟩

end RCompress.Brotli.Rolling
