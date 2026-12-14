import RCompress.Formats.Deflate.SplicePiece
import RCompress.Formats.Deflate.SpliceHeader
import RCompress.Formats.Deflate.SpliceScan

namespace RCompress.Deflate.Splice
open Wire LZ

def one (r : Dynamic.Rule) (pos fuel : Nat) : Bits →
    Option (Bool × Piece × List Token × Bits)
  | last::false::false::bs => do
    let n := padding (pos+3)
    let (xs,tail) ← Stored.read n 65535 bs
    return (last,.stored (bs.take n) xs,xs.map Token.lit,tail)
  | last::true::false::bs => do
    let (ts,coded,tail) ← entropy standard fuel bs
    return (last,.fixed coded,ts,tail)
  | last::false::true::bs => do
    let (b,hdr,rest) ← extract r bs
    let (ts,coded,tail) ← entropy (custom b) fuel rest
    return (last,.dynamic (hdr++coded),ts,tail)
  | _ => none

variable {r : Dynamic.Rule} {pos fuel : Nat} {bs rest : Bits}
    {a : Piece} {ts : List Token} {last : Bool}

theorem one_sound (got : one r pos fuel bs = some (last,a,ts,rest)) :
    Spells r a ts ∧ a.origin pos ∧ bs = a.bits pos last ++ rest := by
  unfold one at got
  split at got <;> try contradiction
  · obtain ⟨⟨xs,tail⟩,hit,done⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨le,_,spec,rfl⟩ := Stored.read_iff.mp hit
    cases spec with
    | @block gap n check inv len f g h =>
      obtain ⟨_,rfl⟩ := field_iff.mp f
      obtain ⟨_,rfl⟩ := field_iff.mp g
      cases done
      have take (xs : Bits) : (gap++xs).take (padding (pos+3)) = gap := by
        rw [← len,List.take_left]
      simp only [List.append_assoc,take]
      refine ⟨.stored _ _ le,len,?_⟩
      rw [Piece.bits,stays len,show 65535-xs.length = inv by omega]
      simp only [List.cons_append,List.append_assoc]
  · obtain ⟨⟨us,coded,tail⟩,hit,done⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨_,spec,rfl⟩ := (payload standard).mp hit
    cases done
    exact ⟨.fixed spec,trivial,rfl⟩
  · obtain ⟨⟨b,hdr,mid⟩,hit,next⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨head,rfl⟩ := extracted.mp hit
    obtain ⟨⟨us,coded,tail⟩,read,done⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨_,spec,rfl⟩ := (payload (custom b)).mp read
    cases done
    exact ⟨.dynamic head spec,trivial,by simp [Piece.bits]⟩

theorem one_read (valid : Spells r a ts) (origin : a.origin pos)
    (bound : (a.bits pos last).length ≤ fuel) (suffix : Bits) :
    one r pos fuel (a.bits pos last ++ suffix) = some (last,a,ts,suffix) := by
  cases valid with
  | stored gap xs le =>
    have len : gap.length = padding (pos+3) := origin
    have spec : Stored.Spec (padding (pos+3)) xs
        (gap++low 16 xs.length++low 16 (65535-xs.length)++unpack xs) :=
      .block len (field_iff.mpr ⟨by omega,rfl⟩) (field_iff.mpr ⟨by omega,rfl⟩) (by omega)
    have hit := (Stored.read_iff (rest := suffix) (pad := padding (pos+3)) (k := 65535)
      (bs := (gap++low 16 xs.length++low 16 (65535-xs.length)++unpack xs)++suffix)).mpr
        ⟨le,_,spec,rfl⟩
    simp only [Piece.bits,stays len,List.cons_append,one,hit,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rw [← len]
    simp only [List.append_assoc,List.take_left]
  | @fixed xs data ok =>
    have less : ts.length < data.length := by
      obtain ⟨h,rfl⟩ := body_encoding.mp ok;exact body_progress h
    have lt : ts.length < fuel := by simp [Piece.bits] at bound;omega
    have read := (payload (bs := data++suffix) (rest := suffix) standard).mpr ⟨lt,ok,rfl⟩
    simp only [Piece.bits,List.cons_append,one,read,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  | @dynamic b head xs data ok bodyOk =>
    have less : ts.length < data.length := by
      obtain ⟨h,rfl⟩ := body_encoding.mp bodyOk;exact body_progress h
    have lt : ts.length < fuel := by simp [Piece.bits] at bound;omega
    have hit := (extracted (bs := head++(data++suffix)) (rest := data++suffix)).mpr ⟨ok,rfl⟩
    have read := (payload (bs := data++suffix) (rest := suffix) (custom b)).mpr ⟨lt,bodyOk,rfl⟩
    simp only [Piece.bits,List.cons_append,List.append_assoc,one,hit,read,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def]

end RCompress.Deflate.Splice
