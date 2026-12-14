import RCompress.Formats.Deflate.AliasBase

namespace RCompress.Deflate.Variant
open Wire

structure Setup where
  window : Nat
  history : Bytes

/-- A wrapper controls the initial context, checks a content-derived
    trailer and otherwise delegates to an independently specified body. -/
structure Shell where
  opening : ByteReader Setup
  head : Setup → Bytes → Prop
  ending : Bytes → Bytes
  trailer : Bytes → Bytes → Prop
  starts : ∀ {input a suffix}, opening input = some (a,suffix) ↔
    ∃ bs, head a bs ∧ input = bs++suffix
  ends : ∀ {out bs}, trailer out bs ↔ bs = ending out

namespace Shell

abbrev Meaning := Nat → Bytes → Bytes → Bytes → Prop

inductive Word (s : Shell) (payload : Meaning) (out : Bytes) : Bytes → Prop where
  | data {a x body y} :
      s.head a x → payload a.window a.history out body → s.trailer out y →
      Word s payload out (x++body++y)

def check (s : Shell) (k : Nat) (xs : Bytes) : Option (Bytes × Bytes) := do
  let (a,rest) ← s.opening xs
  let (out,r) ← receive .complete a.window a.history k rest
  let trailer := s.ending out
  let (field,suffix) ← cut trailer.length r
  if field = trailer then return (out,suffix) else none

variable {s : Shell} {k : Nat} {xs out tail : Bytes}

theorem exact : s.check k xs = some (out,tail) ↔
    out.length ≤ k ∧ ∃ bs, Word s (File .complete) out bs ∧ xs = bs++tail := by
  constructor
  · intro ok
    obtain ⟨⟨a,r⟩,opened,read⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨y,endBytes⟩,decoded,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨value,remaining⟩,seen,done⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at done
    split at done
    next eq =>
      cases done
      obtain ⟨_,head,rfl⟩ := s.starts.mp opened
      obtain ⟨le,_,body,rfl⟩ := file_iff.mp decoded
      obtain ⟨_,rfl⟩ := cut_iff.mp seen
      exact ⟨le,_,.data head body (s.ends.mpr eq),by simp [List.append_assoc]⟩
    next => contradiction
  · rintro ⟨le,_,spec,rfl⟩
    cases spec with
    | @data a x body y header valid footer =>
      have openEq (r : Bytes) : s.opening (x++r) = some (a,r) :=
        s.starts.mpr ⟨_,header,rfl⟩
      have consume (r : Bytes) : receive .complete a.window a.history k (body++r) = some (out,r) :=
        file_iff.mpr ⟨le,_,valid,rfl⟩
      have eq := s.ends.mp footer
      subst y
      have found := (cut_iff (bs := s.ending out++tail) (tail := tail)
        (n := (s.ending out).length) (front := s.ending out)).mpr ⟨rfl,rfl⟩
      simp [check,openEq,consume,found,List.append_assoc]

theorem included (strict : Word s (Stream .complete) out xs) :
    Word s (File .complete) out xs := by
  cases strict with
  | data header valid tail => exact .data header (accepts valid) tail

end Shell
end RCompress.Deflate.Variant
