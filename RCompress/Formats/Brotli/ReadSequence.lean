import RCompress.Formats.Brotli.ReadTrace

namespace RCompress.Brotli.Resize
open Wire

structure Result where
  seen : Observed
  mark : Option Nat

def sequence (e : Environment) (p : Nat) (h : History) (k v : Nat) :
    Nat → Bits → Option Result
  | 0,_ => none
  | fuel+1,bs => do
    let head ← block e p h k bs v
    if head.last then some ⟨head.seen,head.mark⟩ else
      let n := bs.length-head.seen.rest.length
      let next := head.seen.output
      let left := k-(next.bytes.size-h.bytes.size)
      let tail ← sequence e (p+n) next left head.seen.peak fuel head.seen.rest
      return ⟨tail.seen,FirstPad.connect head.mark n tail.mark⟩

theorem sequence_eq (e : Environment) (p : Nat) (h : History) (k v fuel : Nat) (bs : Bits) :
    (sequence e p h k v fuel bs).map (fun r => r.seen.forget) = blocks e p h k fuel bs := by
  unfold blocks
  induction fuel generalizing p h k v bs with
  | zero => rfl
  | succ fuel ih =>
    rw [sequence,blocksWith]
    have first := block_eq e p h k bs v
    unfold readMeta at first
    rw [← first]
    cases block e p h k bs v with
    | none => rfl
    | some step =>
      simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,Observed.forget]
      split
      next => rfl
      next =>
        simp only [Option.map_bind,Option.pure_def,Function.comp_def,Option.map_some,
          ← ih _ _ _ step.seen.peak]
        cases sequence e (p+(bs.length-step.seen.rest.length)) step.seen.output
          (k-(step.seen.output.bytes.size-h.bytes.size)) step.seen.peak fuel step.seen.rest <;> rfl

variable {e : Environment} {p k v fuel : Nat} {h : History} {bs : Bits} {result : Result}

theorem trace (got : sequence e p h k v fuel bs = some result) :
    ∃ a ss, Tracked e p h result.seen.output a ss result.mark ∧
      bs = a ++ result.seen.rest ∧ result.seen.peak = max v (bound ss) := by
  induction fuel generalizing p h k v bs result with
  | zero => contradiction
  | succ fuel ih =>
    rw [sequence] at got
    obtain ⟨⟨last,seen,mark⟩,head,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨a,xs,step,eq,peak⟩ := block_run head
    dsimp only at step eq peak
    cases last with
    | true =>
      cases more
      exact ⟨_,_,.last step,eq,peak⟩
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind] at more
      obtain ⟨next,run,done⟩ := Option.bind_eq_some_iff.mp more
      cases done
      have length : bs.length-seen.rest.length = a.length := by
        rw [eq,List.length_append];omega
      rw [length] at run ⊢
      obtain ⟨b,ys,later,tail,finalPeak⟩ := ih run
      refine ⟨_,_,.more step later,?_,?_⟩
      · rw [eq,tail,List.append_assoc]
      · simp only [append,finalPeak,peak,Nat.max_assoc]

end RCompress.Brotli.Resize
