import RCompress.Formats.Brotli.Body

namespace RCompress.Brotli
open Wire

def Compressed (e : Environment) (h : History) (n : Nat) (result : History) (bits : Bits) :=
  ∃ s c a b, (coding e.large).accepts (s,c) a ∧ Body e c s h n result b ∧ bits = a ++ b

def compressedWith (exec : Execute) (e : Environment) (h : History) (n : Nat) (bits : Bits) :
    Option (History × Bits) := do
  let ((s,c),rest) ← (coding e.large).run bits
  runWith exec e c s h n rest

def compressed (e : Environment) := compressedWith (issue e) e

variable {e : Environment} {h result : History} {n : Nat} {bits rest : Bits}

theorem compressed_iff : compressed e h n bits = some (result,rest) ↔
    ∃ front, Compressed e h n result front ∧ bits = front ++ rest := by
  constructor
  · intro got
    obtain ⟨⟨⟨s,c⟩,tail⟩,head,body⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨a,first,rfl⟩ := (Grammar.run_iff ..).mp head
    obtain ⟨b,last,rfl⟩ := run_iff.mp body
    exact ⟨_,⟨s,c,a,b,first,last,rfl⟩,(List.append_assoc ..).symm⟩
  · rintro ⟨_,⟨s,c,a,b,first,last,rfl⟩,rfl⟩
    rw [compressed,compressedWith,List.append_assoc,Grammar.run_append _ first]
    exact last.complete rest

theorem Compressed.size (ok : Compressed e h n result bits) :
    result.bytes.size = h.bytes.size+n := by
  obtain ⟨_,_,_,_,_,body,_⟩ := ok
  exact body.size

theorem compressed_size (ok : compressed e h n bits = some (result,rest)) :
    result.bytes.size = h.bytes.size+n ∧ rest.length ≤ bits.length := by
  obtain ⟨_,spec,rfl⟩ := compressed_iff.mp ok
  exact ⟨spec.size,by simp⟩

end RCompress.Brotli
