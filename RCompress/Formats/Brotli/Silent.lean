import RCompress.Formats.Brotli.Instruction

/-! A silent command can occur if codebooks have one symbol and a
    dictionary transformation deletes the whole word. A category switch
    itself cannot be silent, since every block count needs extra bits. -/
namespace RCompress.Brotli
open Wire LZ

theorem no_tail {α : Type} {g : Grammar α} {x rest}
    (ok : g.run [] = some (x,rest)) : rest = [] :=
  List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Grammar.consumed ok))

theorem count_needs_bits (book : Code) (x : Nat) (rest : Bits) :
    (blockCount book).run [] ≠ some (x,rest) := by
  intro e
  rw [blockCount,Grammar.run_bind] at e
  obtain ⟨⟨tag,r⟩,got,more⟩ := Option.bind_eq_some_iff.mp e
  have := no_tail got
  subst r
  change Band.parse blockCounts tag [] = some (x,rest) at more
  obtain ⟨b,cell,read⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨_,_⟩,head,_⟩ := Option.bind_eq_some_iff.mp read
  have len := congrArg List.length (readLow_iff.mp head).2
  rw [List.length_nil,List.length_append,low_length] at len
  have positive : blockCounts.all (fun q => decide (0 < q.width)) = true := by decide +kernel
  have pos : 0 < b.width := of_decide_eq_true (List.all_eq_true.mp positive _
    (List.mem_of_getElem? cell))
  omega

def Decreased (a b : Category) := b = a ∨ b.remaining < a.remaining

theorem silent_category {s next : Category} {bits : Bits} (ok : s.request.run [] = some (next,bits)) :
    Decreased s next := by
  unfold Category.request at ok
  split at ok
  · cases ok
    exact .inl rfl
  next codes =>
    split at ok
    next left =>
      cases ok
      exact .inr (by simp only; omega)
    next =>
      simp only [Grammar.run_bind] at ok
      obtain ⟨⟨_,r⟩,t,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨x,tail⟩,count,_⟩ := Option.bind_eq_some_iff.mp more
      have := no_tail t
      subst r
      exact False.elim (count_needs_bits _ _ _ count)

theorem silent_command {c : Coding} {s next : Category} {cmd : Command} {rest : Bits}
    (ok : (command c s).run [] = some ((cmd,next),rest)) : Decreased s next := by
  simp only [command,Grammar.run_bind] at ok
  obtain ⟨⟨kind,r⟩,top,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,mid⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨_,_⟩,_,tail⟩ := Option.bind_eq_some_iff.mp mid
  dsimp only at tail
  split at tail
  · rw [Grammar.run_bind] at tail
    obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp tail
    simp only [Grammar.run_pure,Option.some.injEq,Prod.mk.injEq] at done
    rw [← done.1.2]
    exact silent_category top
  · contradiction

theorem silent_reference {t c d r q ins v s tail}
    (ok : (reference t c d r q ins).run [] = some ((v,s),tail)) : Decreased d s := by
  unfold reference at ok
  split at ok
  · simp only [Grammar.run_bind,Grammar.run_pure,Option.bind_some,Option.bind_eq_some_iff,
      Prod.exists,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,_,_,_,_,_,⟨_,rfl⟩,_⟩ := ok
    exact .inl rfl
  · simp only [Grammar.run_bind,Grammar.run_pure,Option.bind_some,Option.bind_eq_some_iff,
      Prod.exists,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,_,top,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,rfl⟩,_⟩ := ok
    exact silent_category top

def Categories.rank (s : Categories) := s.commands.remaining + s.distances.remaining

theorem silent_instruction {t c s r x y k op tail}
    (got : (instruction t c s r x y k).run [] = some (op,tail)) (empty : op.literals = []) :
    op.categories = s ∨ op.categories.rank < s.rank := by
  rw [instruction,Grammar.run_bind] at got
  obtain ⟨⟨⟨q,i⟩,bs⟩,first,more⟩ := Option.bind_eq_some_iff.mp got
  have step := silent_command first
  have := no_tail first
  subst bs
  dsimp only at more
  split at more
  · contradiction
  rw [Grammar.run_bind] at more
  obtain ⟨⟨ins,r'⟩,l,rest⟩ := Option.bind_eq_some_iff.mp more
  have size := literals_count l
  have := no_tail l
  subst r'
  dsimp only at rest
  split at rest
  · cases rest
    have zero : q.insert = 0 := by
      change ins.bytes = [] at empty
      rw [empty] at size
      simpa using size.symm
    rw [zero,literals,Grammar.run_pure] at l
    cases l
    rcases step with rfl | lt
    · exact Or.inl rfl
    · exact Or.inr (Nat.add_lt_add_right lt _)
  · rw [Grammar.run_bind] at rest
    obtain ⟨⟨⟨_,d⟩,_⟩,ref,done⟩ := Option.bind_eq_some_iff.mp rest
    have dist := silent_reference ref
    simp only [Grammar.run_pure,Option.some.injEq,Prod.mk.injEq] at done
    obtain ⟨rfl,rfl⟩ := done
    have zero : q.insert = 0 := by
      change ins.bytes = [] at empty
      rw [empty] at size
      simpa using size.symm
    rw [zero,literals,Grammar.run_pure] at l
    cases l
    rcases step with rfl | ilt <;> rcases dist with rfl | dlt
    · exact .inl rfl
    · exact .inr (Nat.add_lt_add_left dlt _)
    · exact .inr (Nat.add_lt_add_right ilt _)
    · exact .inr (Nat.add_lt_add ilt dlt)

theorem unchanged_copy {e h v u} (spec : CopySpec e h v u)
    (size : u.bytes.size = h.bytes.size) (positive : 0 < v.length) : u = h := by
  cases spec with
  | localCopy _ _ len eq =>
    have n := congrArg List.length eq
    simp only [List.length_append,len,Array.length_toList] at n
    simp only at size
    omega
  | shared off avail _ _ len eq =>
    have n := congrArg List.length eq
    simp only [List.length_append,head_size _ avail,len,Array.length_toList] at n
    simp only at size
    omega
  | @transformed _ word _ _ _ _ _ =>
    have z : word = [] := by simpa [History.put] using size
    simp [History.put,z]

def Instruction.sized (op : Instruction) : Prop :=
  match op.reference with
  | none => True
  | some v => 0 < v.length

instance (op : Instruction) : Decidable op.sized := by
  unfold Instruction.sized
  split <;> infer_instance

theorem unchanged {e c s h k op next}
    (planOk : (plan e c s h k).accepts op [])
    (action : Applies e h op next) (size : next.bytes.size = h.bytes.size) (valid : op.sized) :
    next = h ∧ (op.categories = s ∨ op.categories.rank < s.rank) := by
  have grew := action.grows
  have empty : op.literals = [] := List.length_eq_zero_iff.mp (by omega)
  have input : (plan e c s h k).run [] = some (op,[]) :=
    Grammar.run_append _ planOk []
  refine ⟨?_,silent_instruction input empty⟩
  have eq : h.put op.literals = h := by simp [History.put,empty]
  unfold Applies at action
  unfold Instruction.sized at valid
  rw [eq] at action
  cases tag : op.reference <;> rw [tag] at action valid
  · exact action
  · exact unchanged_copy action size valid

end RCompress.Brotli
