import RCompress.Spec.FlatGrammar

namespace RCompress.Brotli.Run
open Wire PrefixCode

variable {s l k w : Nat} {es : List Nat} {code : Code} {ops : List Op}

theorem usedLetters (on : Supported code ops) (h : Counts w ops l k) :
    (0 < l → code.Active w) ∧ (0 < k → code.Active (tag w)) := by
  induction h with
  | nil => simp
  | direct eq _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp on
    rw [eq] at head
    exact ⟨fun _ => head,(ih tail).2⟩
  | chain eq _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp on
    rw [eq] at head
    exact ⟨(ih tail).1,fun _ => head⟩

theorem alternatives (built : buildCL s es = some code) :
    s+es.length = 18 ∨ complete 5 (placeLengths (List.replicate s 0 ++ es)) = some code := by
  unfold buildCL at built
  dsimp only at built
  split at built
  · split at built
    · exact .inl (by assumption)
    · contradiction
  · exact .inr built

theorem repeat_cost (built : complete 5 (placeLengths (List.replicate s 0 ++ es)) = some code) :
    (code.word 16).length = (List.replicate s 0 ++ es)[8]?.getD 0 := by
  obtain ⟨fit,_,rfl⟩ := complete_inv built
  change (word .shorterFirst _ 16).length = _
  rw [book_size,width,placeLengths,List.getElem?_map,List.getElem?_range (by decide : 16 < 18)]
  rfl

theorem repeat_header (skip : s ≤ 3)
    (built : complete 5 (placeLengths (List.replicate s 0 ++ es)) = some code)
    (uses : 0 < (code.word 16).length) :
    12 ≤ (fields es).length ∧ ((code.word 16).length = 1 → 14 ≤ (fields es).length) := by
  let ws := List.replicate s 0 ++ es
  have value : (code.word 16).length = width ws 8 := repeat_cost built
  rw [value] at uses ⊢
  have inside := width_pos uses
  have active := List.mem_of_getElem? (width_spec uses).1
  have contribute := fields_cost es
  unfold ws at inside
  rw [List.length_append,List.length_replicate] at inside
  refine ⟨by omega,fun eq => ?_⟩
  rw [eq] at active
  have hit : 1 ∈ es := by simpa [ws] using active
  have := contribute.2 hit;omega

theorem low_body (mix : Mix 4 256 l k) (counts : Counts 8 ops l k)
    {a : Alphabet} (on : Supported (.regular a) ops) :
    l + ((a.word 16).length+2)*k ≤ (encode (.regular a) ops).length ∧
    (k ≤ 3 → 170 ≤ l) ∧ (0 < k → 0 < (a.word 16).length) := by
  obtain ⟨left,right⟩ := usedLetters on counts
  have direct : l ≤ (a.word 8).length*l := by
    by_cases low : 0 < l
    · exact Nat.le_mul_of_pos_left l (a.progress (left low))
    · rw [show l = 0 by omega];simp
  refine ⟨?_,?_,fun pos => a.progress (right pos)⟩
  · rw [counts.wire]
    change _ ≤ ((a.word 8).length+0)*l + ((a.word 16).length+2)*k
    exact Nat.add_le_add direct (Nat.le_refl _)
  · intro short
    have le := Nat.le_trans (mix.bound (by decide)).2.2 (monotone (by decide) short)
    rw [show capacity 4 3 = 86 by decide] at le;omega

theorem flat_minimum {c : Code} {xs : Bits} (all : Flat c)
    (accepted : (prefixCode 256).accepts c xs) : 28 ≤ xs.length := by
  obtain ⟨mode,fieldsList,cl,script,endState,skip,built,on,ok,rfl⟩ := recover all accepted
  rw [witness,List.length_append,List.length_append,low_length]
  rcases alternatives built with single|regular
  · have := fields_cost fieldsList;omega
  have header := repeat_header skip regular
  obtain ⟨fit,_,rfl⟩ := complete_inv regular
  obtain ⟨l,k,cost,mix,_⟩ := summarize ok (by decide) (by decide)
    (by simp [fresh])
  obtain ⟨size,small,rep⟩ := low_body mix cost on
  by_cases many : k ≤ 3
  · have := small many
    exact Nat.le_trans (by omega : 28 ≤ l) (Nat.le_trans (Nat.le_add_right ..)
      (Nat.le_trans size (Nat.le_add_left ..)))
  have pos := rep (by omega)
  obtain ⟨limit,penalty⟩ := header pos
  let a := fastBook .shorterFirst (placeLengths (List.replicate mode 0 ++ fieldsList)) fit
  change 0 < (a.word 16).length at pos
  change (a.word 16).length = 1 → _ at penalty
  change l+((a.word 16).length+2)*k ≤ _ at size
  by_cases one : (a.word 16).length = 1
  · have := penalty one
    rw [one] at size;omega
  have enough := Nat.mul_le_mul_right k (show 4 ≤ (a.word 16).length+2 by omega)
  omega

end RCompress.Brotli.Run
