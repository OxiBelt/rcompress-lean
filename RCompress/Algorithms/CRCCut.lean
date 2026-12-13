import RCompress.Algorithms.CRCRepeat
import RCompress.Checksum.PrefixLaw

namespace RCompress.CRC

def scheduleWith (get : Nat → Nat → Word) : LZ.Updates Word :=
  ⟨update,fun d n a b y => y ^^^ product (get d n) (b ^^^ a)⟩

theorem preserves {get : Nat → Nat → Word} (correct : ∀ d n, 0 < d → get d n = factor d n)
    (seed : Word) : LZ.Preserves (scheduleWith get) (run seed) := by
  constructor
  · intro h x
    rw [append,scheduleWith,update_eq]
    rfl
  · intro h xs n pos
    simp only [scheduleWith,correct _ _ pos,append]
    exact copy_eq h xs pos _ n

theorem exact (seed : Word) : LZ.Preserves (scheduleWith factor) (run seed) :=
  preserves (fun _ _ _ => rfl) seed

def finish (s : Word) := (s ^^^ init).toNat

theorem atCut (h out : Bytes) {d i : Nat} (valid : LZ.Copy h d out) (fit : i ≤ out.length) :
    finish (copy d i (run init (h.take (h.length-d))) (run init h)
      (run init (h.take (h.length-d+i%d)))) = digest (h++out.take i) :=
  congrArg finish ((exact init).interval valid fit)

end RCompress.CRC
