import RCompress.Formats.Brotli.ReadSequence
import RCompress.Formats.Brotli.WindowImage

namespace RCompress.Brotli.Resize
open Wire

def capture (ctx : ContextTables) (src : Sources) (shared : Bool) (k : Nat) (xs : Bytes) :
    Option (Profile × Bytes) := do
  let (w,bs) ← (window shared).run (unpack xs)
  let e := environment ctx src w
  let p := 8*xs.length-bs.length
  let r ← sequence e p {} k 0 bs.length bs
  let unused := r.seen.rest
  if unused.length < 8 ∧ unused = List.replicate unused.length false then
    let n := r.mark.getD (bs.length-unused.length)
    some (⟨w,r.seen.peak,n⟩,r.seen.output.bytes.toList)
  else none

variable {ctx : ContextTables} {src : Sources} {shared : Bool} {k : Nat}
  {xs out : Bytes} {p : Profile}

theorem decode_eq (ctx : ContextTables) (src : Sources) (shared : Bool) (k : Nat) (xs : Bytes) :
    (capture ctx src shared k xs).map Prod.snd = decode ctx src shared k xs := by
  rw [capture,decode,decodeWith]
  cases (window shared).run (unpack xs) with
  | none => rfl
  | some pair =>
    obtain ⟨w,bs⟩ := pair
    let e := environment ctx src w
    let pos := 8*xs.length-bs.length
    have left := sequence_eq e pos {} k 0 bs.length bs
    unfold blocks at left
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [← left]
    cases sequence e pos {} k 0 bs.length bs with
    | none => rfl
    | some r =>
      simp only [Option.bind_some,Option.map_some,Observed.forget]
      split <;> rfl

theorem sound (result : capture ctx src shared k xs = some (p,out)) :
    Certified ctx src shared xs out p ∧ out.length ≤ k := by
  have decoded := decode_eq ctx src shared k xs
  rw [result,Option.map_some] at decoded
  refine ⟨?_,(decode_iff.mp decoded.symm).1⟩
  obtain ⟨⟨w,bs⟩,word,more⟩ := Option.bind_eq_some_iff.mp result
  have valid := window_valid word
  have start := original word
  have le := congrArg List.length start
  rw [unpack_length,List.length_append] at le
  dsimp only at more
  rw [show 8*xs.length-bs.length = w.wire.length by omega] at more
  obtain ⟨r,seen,done⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨a,ss,record,body,measure⟩ := trace seen
  split at done
  next fill =>
    cases done
    have len := congrArg List.length body
    rw [List.length_append] at len
    have pad : padding (w.wire++a).length = r.seen.rest.length := by
      rw [padding,List.length_append]; omega
    refine ⟨valid,_,_,_,_,record,rfl,?_,by simp [measure],?_⟩
    · apply unpack_injective
      rw [unpack_pack,align,pad,← fill.2,List.append_assoc,← body,start]
    · simp [FirstPad.split,show bs.length-r.seen.rest.length = a.length by omega]
  next => contradiction

theorem exists_iff :
    (∃ p, capture ctx src shared k xs = some (p,out)) ↔
      out.length ≤ k ∧ Stream ctx src shared xs out := by
  rw [← decode_iff,← decode_eq,Option.map_eq_some_iff]
  simp

end RCompress.Brotli.Resize
