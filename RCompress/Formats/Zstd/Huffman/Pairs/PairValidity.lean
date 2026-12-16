import RCompress.Formats.Zstd.Huffman.Pairs.ForwardRead

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

variable {a : Origin} {n : Nat} {bs out finalBytes : Bytes}

theorem inversion (ok : readInto a out n bs = some finalBytes) :
    ∃ xs, Valid a xs ∧ xs.length = n ∧ bs = place a xs ∧ finalBytes = xs.reverse ++ out := by
  induction bs generalizing n out with
  | nil => rcases n with _|_|n <;> contradiction
  | cons u us ih =>
    rcases n with _|_|m
    · cases us with
      | nil =>
        rw [readInto] at ok
        split at ok
        next h => cases ok;subst u;exact ⟨[],by simp [Valid],rfl,by rw [place],rfl⟩
        next => contradiction
      | cons => contradiction
    · cases us with
      | nil =>
        rw [readInto] at ok
        split at ok
        next h =>
          cases ok
          obtain ⟨yes,eq⟩ := inverse (a := a) (bounds u).1
          refine ⟨[restore a (lo u)],by simpa [Valid] using yes,rfl,?_,by simp⟩
          rw [place,eq,← h,join]
        next => contradiction
      | cons => contradiction
    · rw [readInto] at ok
      obtain ⟨xs,valid,len,rfl,eq⟩ := ih ok
      obtain ⟨p,left⟩ := inverse (a := a) (bounds u).1
      obtain ⟨q,right⟩ := inverse (a := a) (bounds u).2
      refine ⟨restore a (lo u)::restore a (hi u)::xs,
        List.forall_mem_cons.mpr ⟨p,List.forall_mem_cons.mpr ⟨q,valid⟩⟩,
        by simp [len],?_,by simp [eq]⟩
      rw [place,lane,left,right,join]

theorem read_sound {xs : Bytes} (ok : read a n bs = some xs) :
    Stream (book a).alphabet n xs bs := by
  obtain ⟨ys,valid,len,eq,e⟩ := inversion ok
  rw [List.append_nil] at e
  subst xs
  refine stream_iff.mpr ⟨by rw [List.length_reverse,len],?_,?_⟩
  · exact fun x h => valid _ (List.mem_reverse.mp h)
  · rw [encode,List.reverse_reverse,eq]

end RCompress.Zstd.Huffman.Pairs
