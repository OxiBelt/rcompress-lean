import RCompress.Formats.Deflate.AliasBase

namespace RCompress.Deflate.Variant
open Wire LZ

variable {rule : Dynamic.Rule} {w pos : Nat} {h out xs : Bytes}
  {bs : Bits} {rs : List Record} {r : Record} {last : Bool}

theorem block_room (ok : Section rule pos last r bs) :
    4+r.atoms.length ≤ bs.length := by
  cases ok with
  | stored spec =>
    cases spec with
    | block _ len suffix _ =>
      have := len.1
      have := suffix.1
      simp only [Record.atoms,List.length_cons,List.length_map,List.length_append,unpack_length]
      omega
  | fixed events =>
    have := events.length
    simp only [Record.atoms,List.length_cons];omega
  | coded _ events =>
    have := events.length
    simp only [Record.atoms,List.length_cons,List.length_append];omega

theorem demand (ok : Script rule pos rs bs) :
    4*rs.length+(atoms rs).length ≤ bs.length := by
  induction ok with
  | last endCode =>
    rw [one,List.length_singleton]
    exact block_room endCode
  | more head _ ih =>
    have := block_room head
    rw [append,List.length_append,List.length_cons,List.length_append]
    omega

theorem budget (ok : Program rule rs xs) :
    0 < rs.length ∧ 4*rs.length+(atoms rs).length ≤ 8*xs.length := by
  obtain ⟨data,pad,script,short,eq⟩ := ok
  have len := congrArg List.length eq
  rw [unpack_length,List.length_append] at len
  have := demand script
  exact ⟨List.length_pos_iff.mpr (cost script).2.1,by omega⟩

theorem output_room (ok : File rule w h out xs) :
    ∃ n, 0 < n ∧ 4*n ≤ 8*xs.length ∧ out.length ≤ (8*xs.length-4*n)*258 := by
  obtain ⟨rs,parsed,expanded⟩ := ok
  obtain ⟨pos,cap⟩ := budget parsed
  have len : out.length ≤ (atoms rs).length*258 := expanded.bound
  have room : (atoms rs).length ≤ 8*xs.length-4*rs.length := by omega
  exact ⟨rs.length,pos,by omega,Nat.le_trans len (Nat.mul_le_mul_right 258 room)⟩

end RCompress.Deflate.Variant
