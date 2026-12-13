import RCompress.Cost.AuxOptimal

namespace RCompress.Brotli.Run.Aux
open Wire PrefixCode

def trim : List Nat → List Nat
  | [] => []
  | w::ws =>
    let tail := trim ws
    if w = 0 ∧ tail = [] then [] else w::tail

def paddedTo (n : Nat) (ws : List Nat) := ws ++ List.replicate (n-ws.length) 0

variable {ws ys : List Nat} {n i k : Nat} {c : Code}

theorem trim_ok (ws : List Nat) :
    Closed (trim ws) ∧ (trim ws).length ≤ ws.length ∧ paddedTo ws.length (trim ws) = ws := by
  induction ws with
  | nil => simp [trim,Closed,paddedTo]
  | cons w ws ih =>
    obtain ⟨closed,len,eq⟩ := ih
    rw [trim];split
    next stop =>
      obtain ⟨rfl,h⟩ := stop
      simp [h,paddedTo] at eq
      simp [Closed,paddedTo,List.replicate_succ,eq]
    next stay =>
      refine ⟨?_,Nat.succ_le_succ len,?_⟩
      · cases h : trim ws with
        | nil => simp [h] at stay;simp [Closed,stay]
        | cons x xs =>
          rw [h] at closed
          simpa [Closed] using closed
      · simpa [paddedTo] using congrArg (w::·) eq

theorem width_pad (ws : List Nat) (n i : Nat) :
    width (paddedTo n ws) i = width ws i := by
  by_cases pos : i < ws.length
  · simp [paddedTo,width,List.getElem?_append_left pos]
  by_cases low : i < (paddedTo n ws).length
  · unfold paddedTo at low ⊢
    rw [width,List.getElem?_eq_getElem low,List.getElem_append_right (by omega : ws.length ≤ i),
      List.getElem_replicate,width,List.getElem?_eq_none (by omega)]
    rfl
  · simp [width,List.getElem?_eq_none (Nat.le_of_not_gt low),List.getElem?_eq_none (Nat.le_of_not_gt pos)]

theorem count_pad (ws : List Nat) (n : Nat) (pos : 0 < k) :
    (paddedTo n ws).count k = ws.count k := by
  simp [paddedTo,List.count_append,List.count_replicate,Nat.ne_of_lt pos]

theorem used_pad (ws : List Nat) (n k : Nat) : used (paddedTo n ws) k = used ws k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [used,used,ih,count_pad _ _ (Nat.zero_lt_succ _)]

theorem word_pad (ws : List Nat) (n i : Nat) :
    word .shorterFirst (paddedTo n ws) i = word .shorterFirst ws i := by
  rw [word,word,width_pad]
  by_cases live : 0 < width ws i
  · simp only [numeral,base,used_pad,count_pad _ _ live]
    rw [paddedTo,
      List.take_append_of_le_length (Nat.le_of_lt (width_pos live))]
  · rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt live)];rfl

def Canonical (c : Code) (ws : List Nat) :=
  ∀ i, (c.Active i ↔ 0 < width ws i) ∧ c.word i = word .shorterFirst ws i

theorem canonical_book (ok : Input n ws) : Canonical (book ok) ws :=
  fun _ => ⟨Iff.rfl,rfl⟩

theorem Canonical.has (same : Canonical c ws) : Has c ws :=
  fun i => ⟨(same i).1,fun _ => by rw [(same i).2,book_size]⟩

theorem Canonical.pad : Canonical c (paddedTo n ws) ↔ Canonical c ws := by
  simp only [Canonical,width_pad,word_pad]

theorem Has.pad : Has c (paddedTo n ws) ↔ Has c ws := by simp only [Has,width_pad]

theorem trimmed (fit : Fits ws 15) (full : used ws 15 = 32768) : Input ws.length (trim ws) := by
  obtain ⟨closed,len,eq⟩ := trim_ok ws
  refine ⟨len,fun i h => fit.2 _ ?_,?_,closed⟩
  · exact eq ▸ (show i ∈ paddedTo ws.length (trim ws) from List.mem_append_left _ h)
  · rw [← eq] at full
    rwa [used_pad] at full

end RCompress.Brotli.Run.Aux
