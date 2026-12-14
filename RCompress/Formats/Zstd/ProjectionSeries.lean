import RCompress.Formats.Zstd.ProjectionFrame

namespace RCompress.Zstd.Compact
open Seq.Count Retarget.Archive

def sweep (p : Rule) (upper : Nat) : Nat → Bytes → Option Bytes
  | 0,xs => if xs = [] then some [] else none
  | n+1,xs => if xs = [] then some [] else do
    let (f,tail) ← readWith upper xs
    return emit p f xs ++ (← sweep p upper n tail)

/-- Check the outer syntax, without decompressing or checking any
    checksum. Preserve an invalid semantic result under the chosen rule. -/
def project (p : Rule) (xs : Bytes) :=
  if xs = [] then none else sweep p xs.length (xs.length/8) xs

variable {fs : List Frame} {xs ys : Bytes} {p : Rule} {upper fuel : Nat}

theorem sweep_sound (bound : xs.length ≤ upper)
    (got : sweep p upper fuel xs = some ys) : ∃ fs, Series fs xs := by
  induction fuel generalizing xs ys with
  | zero =>
    rw [sweep] at got
    split at got
    · subst xs;exact ⟨[],.empty⟩
    · contradiction
  | succ n ih =>
    rw [sweep] at got
    split at got
    next => subst xs;exact ⟨[],.empty⟩
    next =>
      obtain ⟨⟨f,r⟩,hit,more⟩ := Option.bind_eq_some_iff.mp got
      rw [readWith_eq bound] at hit
      obtain ⟨_,ok,rfl⟩ := frame_iff.mp hit
      obtain ⟨_,go,_⟩ := Option.bind_eq_some_iff.mp more
      rw [List.length_append] at bound
      obtain ⟨_,tail⟩ := ih (by omega) go
      exact ⟨_,.cons ok tail⟩

theorem sweep_ready (ok : Series fs xs) (bound : xs.length ≤ upper)
    (enough : fs.length ≤ fuel) (p : Rule) :
    ∃ ys, sweep p upper fuel xs = some ys ∧ Series (fs.map (lower p)) ys ∧
      ys.length ≤ xs.length ∧ xs.length ≤ ys.length+3*(fs.map changed).sum := by
  induction ok generalizing fuel with
  | empty =>
    have got : sweep p upper fuel [] = some [] := by cases fuel <;> simp [sweep]
    exact ⟨[],got,.empty,Nat.zero_le _,Nat.zero_le _⟩
  | @cons f fs x xs first _ ih =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      have limit := bound
      rw [List.length_append] at limit
      have ne : x++xs ≠ [] := List.ne_nil_of_length_pos (by
        rw [List.length_append]
        have := first.progress
        omega)
      obtain ⟨r,got,series,len,rev⟩ := ih (fuel := n) (by omega) (Nat.le_of_succ_le_succ enough)
      obtain ⟨wire,tight,lo⟩ := frame p first xs
      refine ⟨_,?_,.cons wire series,?_,?_⟩
      · simp [sweep,ne,readWith_eq bound,first.read,got]
      · rw [List.length_append,List.length_append];omega
      · rw [List.length_append,List.length_append,List.map_cons,List.sum_cons];omega

theorem sound (got : project p xs = some ys) : xs ≠ [] ∧ ∃ fs, Series fs xs := by
  rw [project] at got
  split at got
  next => contradiction
  next ne => exact ⟨ne,sweep_sound (Nat.le_refl _) got⟩

theorem ready (ok : Series fs xs) (ne : xs ≠ []) (p : Rule) :
    ∃ ys, project p xs = some ys ∧ ys ≠ [] ∧ Series (fs.map (lower p)) ys ∧
      ys.length ≤ xs.length ∧ xs.length ≤ ys.length+3*(fs.map changed).sum := by
  have len := ok.count
  obtain ⟨ys,got,series,size,lo⟩ := sweep_ready ok (Nat.le_refl _)
    (fuel := xs.length/8) (by omega) p
  rw [project,ite_eq_right ne]
  refine ⟨_,got,?_,series,size,lo⟩
  cases ok with
  | empty => contradiction
  | cons =>
    have := series.count
    rw [List.map_cons,List.length_cons] at this
    exact List.ne_nil_of_length_pos (by omega)

end RCompress.Zstd.Compact
