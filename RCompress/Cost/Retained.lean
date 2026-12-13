import RCompress.Algorithms.GapBank

namespace RCompress.Brotli.Write.Train
open PrefixCode

variable {n : Nat} {xs ws hist : List Nat} {rows more : List (List Nat)} {e x : Entry}

theorem kept (hist : List Nat) (rows : List (List Nat)) (e : Entry) :
    let x := rows.foldl (update hist) e
    x = e ∨ ∃ ws ∈ rows, quote hist ws = some x := by
  induction rows generalizing e with
  | nil => exact .inl rfl
  | cons w ws ih =>
    rw [List.foldl_cons]
    rcases ih (update hist e w) with eq|⟨r,mem,found⟩
    · dsimp only at eq ⊢
      rw [eq,update]
      split
      · exact .inl rfl
      · split
        next hit =>
          split
          · exact .inr ⟨w,List.mem_cons_self ..,hit⟩
          · exact .inl rfl
        next => exact .inl rfl
    · exact .inr ⟨_,List.mem_cons_of_mem _ mem,found⟩

theorem chosen (found : solve (histogram n xs) rows = some e)
    (valid : ∀ w ∈ rows, Model n xs w) :
    ∃ w ∈ rows, Match n xs w e.book := by
  cases rows with
  | nil => contradiction
  | cons w ws =>
    obtain ⟨a,built,result⟩ := Option.bind_eq_some_iff.mp found
    cases result
    have one {b : Entry} {r : List Nat} (m : r ∈ w::ws)
        (ok : quote (histogram n xs) r = some b) : Match n xs r b.book := by
      rw [quote,histogram_size] at ok
      obtain ⟨book,yes,tail⟩ := Option.bind_eq_some_iff.mp ok
      cases tail
      exact assigned (valid _ m) yes
    rcases kept (histogram n xs) ws a with eq|⟨r,mem,fromRow⟩
    · rw [eq]
      exact ⟨w,List.mem_cons_self ..,one (List.mem_cons_self ..) built⟩
    · exact ⟨r,List.mem_cons_of_mem _ mem,one (List.mem_cons_of_mem _ mem) fromRow⟩

theorem improves (src : Source n xs) (sub : rows ⊆ more)
    (valid : ∀ w ∈ more, Model n xs w)
    (old : solve (histogram n xs) rows = some e)
    (new : solve (histogram n xs) more = some x) : x.total ≤ e.total := by
  have legal (w) (m : w ∈ rows) := valid w (sub m)
  obtain ⟨w,mem,ok⟩ := chosen old legal
  obtain ⟨a,found,front⟩ := complete src legal (List.ne_nil_of_mem mem)
  obtain ⟨b,hit,winner⟩ := complete src valid (List.ne_nil_of_mem (sub mem))
  rw [old] at found;cases found
  rw [new] at hit;cases hit
  rw [front.1.correct]
  exact winner.2 _ (sub mem) _ ok

end RCompress.Brotli.Write.Train
