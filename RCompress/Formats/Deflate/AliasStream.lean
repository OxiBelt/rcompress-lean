import RCompress.Formats.Deflate.AliasScript

namespace RCompress.Deflate.Variant
open Wire LZ

def Program (rule : Dynamic.Rule) (rs : List Record) (xs : Bytes) :=
  ∃ data pad, Script rule 0 rs data ∧ pad.length < 8 ∧ unpack xs = data++pad

def File (rule : Dynamic.Rule) (w : Nat) (h out xs : Bytes) :=
  ∃ rs, Program rule rs xs ∧ Expands (Fused.policy w) h (atoms rs) out

def collect (rule : Dynamic.Rule) (k : Nat) (xs : Bytes) : Option (List Record × Bytes) := do
  let (rs,rest) ← scan rule 0 k (8*xs.length/3) (unpack xs)
  return (rs,byteTail rest)

def receive (rule : Dynamic.Rule) (w : Nat) (h : Bytes) (k : Nat) (xs : Bytes) :
    Option (Bytes × Bytes) := do
  let (rs,tail) ← collect rule k xs
  let p := Fused.policy w
  let (out,_) ← (feed p (start p h k) (atoms rs)).toOption
  return (out,tail)

variable {rule : Dynamic.Rule} {k w : Nat} {rs : List Record} {h out xs tail : Bytes}

theorem collect_iff :
    collect rule k xs = some (rs,tail) ↔
    (atoms rs).length ≤ k ∧ ∃ front, Program rule rs front ∧ xs = front++tail := by
  constructor
  · intro got
    obtain ⟨⟨_,r⟩,run,done⟩ := Option.bind_eq_some_iff.mp got
    cases done
    obtain ⟨_,bound,a,legal,eq⟩ := scan_sound run
    obtain ⟨pad,short,final⟩ := byteTail_spec r
    rw [final,← List.append_assoc] at eq
    have len := congrArg List.length eq
    rw [unpack_length,List.length_append,unpack_length] at len
    have multiple : (a++pad).length%8 = 0 := by omega
    refine ⟨bound,pack (a++pad),⟨a,pad,legal,short,?_⟩,?_⟩
    · rw [unpack_pack,align_already multiple]
    · apply unpack_injective
      rw [eq,unpack_append,unpack_pack,align_already multiple]
  · rintro ⟨bound,front,⟨a,pad,wire,short,eq⟩,rfl⟩
    have size := congrArg List.length eq
    rw [unpack_length,List.length_append] at size
    have fuel : rs.length ≤ 8*(front++tail).length/3 := by
      rw [List.length_append];have := (cost wire).1;omega
    rw [collect,unpack_append,eq,List.append_assoc,scan_complete wire bound fuel]
    simp [byteTail_append short]

theorem file_iff :
    receive rule w h k xs = some (out,tail) ↔
      out.length ≤ k ∧ ∃ front, File rule w h out front ∧ xs = front++tail := by
  constructor
  · intro got
    obtain ⟨⟨rs,r⟩,parsed,final⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨data,t⟩,sent,done⟩ := Option.bind_eq_some_iff.mp final
    cases done
    obtain ⟨_,_,wire,rfl⟩ := collect_iff.mp parsed
    let p := Fused.policy w
    have success : feed p (start p h k) (atoms rs) = .ok (out,t) := by
      cases hit : feed p (start p h k) (atoms rs) with
      | error => rw [hit] at sent;contradiction
      | ok => rw [hit] at sent;cases sent;rfl
    obtain ⟨sem,limit,_⟩ := feed_iff.mp success
    exact ⟨limit,_,⟨_,wire,sem⟩,rfl⟩
  · rintro ⟨bound,_,⟨rs,wire,sem⟩,rfl⟩
    have hit := (collect_iff (tail := tail)).mpr ⟨Nat.le_trans sem.progress bound,_,wire,rfl⟩
    have success := (feed_iff (k := k)).mpr ⟨sem,bound,rfl⟩
    simp [receive,hit,success,Except.toOption]

end RCompress.Deflate.Variant
