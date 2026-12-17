import RCompress.Formats.Zlib.Preset.ProbeWire

namespace RCompress.Zlib.Preset
open Wire LZ

/-- Read the exact probe with three output slots and no trailing data. -/
def run (rule : Deflate.Dynamic.Rule) (w : Nat) (h : Bytes) (i : Nat) : Option Bytes := do
  let (out,tail) ← Deflate.readStream rule w h 3 (probe i)
  if tail = [] then some out else none

def observeAt (rule : Deflate.Dynamic.Rule) (w : Nat) (h : Bytes) (i : Nat) :=
  (run rule w h i).bind (fun x => x[0]?)

variable {w i : Nat} {h out : Bytes} {rule : Deflate.Dynamic.Rule}

theorem parsed : run rule w h i = some out ↔
    out.length ≤ 3 ∧ Deflate.Stream rule w h out (probe i) := by
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists]
  constructor
  · rintro ⟨a,b,got,done⟩
    split at done
    next empty =>
      cases done
      subst b
      simpa [Deflate.stream_iff] using got
    next => contradiction
  · rintro ⟨le,ok⟩
    exact ⟨out,[],Deflate.stream_iff.mpr ⟨le,_,ok,(List.append_nil _).symm⟩,rfl⟩

theorem firstByte (bounded : i < 32768)
    (got : Deflate.Stream rule w h out (probe i)) :
    i < h.length ∧ out.length = 3 ∧ out[0]? = slot h i := by
  have step := (exact bounded).mp got
  have hit := step.2.2.2.1
  have len := step.2.1
  refine ⟨hit,len,?_⟩
  have head := step.2.2.2.2 0 (by omega)
  rw [Nat.add_zero,List.getElem?_append_left (by omega)] at head
  rw [slot,List.getElem?_reverse hit,head,show h.length-(i+1) = h.length-1-i by omega]

theorem present (rule : Deflate.Dynamic.Rule) (hit : i < h.length) (small : i < w)
    (limit : w ≤ 32768) :
    run rule w h i = some (periodic h (i+1) 3) :=
  parsed.mpr ⟨by simp,(Deflate.Context.Spells.output (spelled rule (by omega))).mpr
    (expands hit small limit)⟩

theorem observation (rule : Deflate.Dynamic.Rule) (h : Bytes) (small : i < w)
    (limit : w ≤ 32768) :
    observeAt rule w h i = slot h i := by
  have bounded : i < 32768 := by omega
  by_cases hit : i < h.length
  · have good := present rule hit small limit
    rw [observeAt,good,Option.bind_some]
    exact (firstByte bounded (parsed.mp good).2).2.2
  · have missing : run rule w h i = none := by
      cases e : run rule w h i with
      | none => rfl
      | some y => exact False.elim (hit (firstByte bounded (parsed.mp e).2).1)
    simp only [observeAt,missing,Option.bind_none,slot]
    exact (List.getElem?_eq_none (by simp;omega)).symm

end RCompress.Zlib.Preset
