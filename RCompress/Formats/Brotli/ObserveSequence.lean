import RCompress.Formats.Brotli.ObserveMeta

namespace RCompress.Brotli.Observe
open Wire Resize

variable {σ : Type} (push : σ → Site → σ)

structure Result (σ : Type) where
  seen : Sample σ
  mark : Option Nat

def sequence (e : Environment) (p : Nat) (h : History) (k : Nat) (v : σ) :
    Nat → Bits → Option (Result σ)
  | 0,_ => none
  | fuel+1,bs => do
    let head ← block push e p h k bs v
    if head.last then some ⟨head.seen,head.mark⟩ else
      let n := bs.length-head.seen.rest.length
      let next := head.seen.output
      let left := k-(next.bytes.size-h.bytes.size)
      let tail ← sequence e (p+n) next left head.seen.state fuel head.seen.rest
      return ⟨tail.seen,FirstPad.connect head.mark n tail.mark⟩

theorem sequence_eq (e : Environment) (p : Nat) (h : History) (k : Nat) (v : σ)
    (fuel : Nat) (bs : Bits) :
    (sequence push e p h k v fuel bs).map (fun r => r.seen.forget) = blocks e p h k fuel bs := by
  unfold blocks
  induction fuel generalizing p h k v bs with
  | zero => rfl
  | succ fuel ih =>
    rw [sequence,blocksWith]
    have first := block_eq push e p h k bs v
    unfold readMeta at first
    rw [← first]
    cases block push e p h k bs v with
    | none => rfl
    | some step =>
      simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,Sample.forget]
      split
      next => rfl
      next =>
        simp only [Option.map_bind,Option.pure_def,Function.comp_def,Option.map_some,
          ← ih _ _ _ step.seen.state]
        cases sequence push e (p+(bs.length-step.seen.rest.length)) step.seen.output
          (k-(step.seen.output.bytes.size-h.bytes.size)) step.seen.state fuel step.seen.rest <;> rfl

variable {e : Environment} {p k fuel : Nat} {h out : History}
  {bs : Bits} {ss : List Site} {mark : Option Nat}

theorem read_sequence (yes : Tracked e p h out bs ss mark)
    (credit : out.bytes.size ≤ h.bytes.size+k) (enough : bs.length ≤ fuel)
    (rest : Bits) (v : σ) :
    sequence push e p h k v fuel (bs++rest) = some ⟨⟨out,rest,ss.foldl push v⟩,mark⟩ := by
  induction yes generalizing k fuel v with
  | last head =>
    have pos := head.erase.progress
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [sequence,read_block push head credit]
      rfl
  | @more p h mid out a b xs ys c d head later ih =>
    have pos := head.erase.progress
    have before := head.erase.grows
    have after := later.erase.grows
    rw [List.length_append] at enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      have room : mid.bytes.size ≤ h.bytes.size+k := by omega
      have le : out.bytes.size ≤ mid.bytes.size+(k-(mid.bytes.size-h.bytes.size)) := by omega
      rw [List.append_assoc,sequence,read_block push head room]
      simp only [Option.bind_eq_bind,Option.bind_some,Bool.false_eq_true,↓reduceIte,
        List.length_append,Nat.add_sub_cancel,ih le (by omega : b.length ≤ fuel),
        Option.pure_def,List.foldl_append]

end RCompress.Brotli.Observe
