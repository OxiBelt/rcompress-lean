import RCompress.Cost.LiteralCanonical

namespace RCompress.Zstd.Literals
open Wire Huffman

variable {b : Book} {xs raw desc : Bytes} {old : Option Book} {h : Header}

theorem treeMinimum (valid : BookSpec b desc) : 2 ≤ desc.length := by
  obtain ⟨_,weights,_⟩ := valid
  cases weights with
  | direct low tag count =>
    rw [List.length_append,(leField_iff.mp tag).2,little_length];omega
  | compressed _ tag _ _ duo =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := duo
    rw [List.length_append,(leField_iff.mp tag).2,little_length,
      List.length_append,Reverse.finish_size]
    omega

theorem fee_floor {n : Nat} {four : Bool}
    (legal : Encodable xs.length (n + (packStreams b four xs).length) four) :
    (packStreams b (layout xs.length) xs).length ≤ (packStreams b four xs).length := by
  by_cases big : 1024 ≤ xs.length
  · have yes : layout xs.length = true := decide_eq_true big
    cases four
    · simp [Encodable] at legal;omega
    · rw [yes];exact Nat.le_refl _
  · have no : layout xs.length = false := decide_eq_false big
    rw [no,one_size]
    cases four
    · rw [one_size];exact Nat.le_refl _
    · have := overhead b xs;omega

def gap (n : Nat) := if n < 1024 then 106 else 109

theorem newGap (many : Training.varied xs) (valid : BookSpec b desc)
    (live : Supported b.alphabet xs) :
    quote (Training.book xs) (Training.emit (Training.book xs)).length xs ≤
    quote b desc.length xs + gap xs.length := by
  have min := treeMinimum valid
  have cap := (Training.encoded many).2
  have depth : b.depth ≤ 11 := by obtain ⟨_,_,comp⟩ := valid;exact comp.2.1
  have best : bodyBits (Training.book xs) xs ≤ bodyBits b xs := Training.optimal b depth live
  unfold quote gap
  by_cases short : xs.length < 1024
  · have no : layout xs.length = false := decide_eq_false (Nat.not_le_of_lt short)
    rw [no,one_size,one_size,ite_eq_left short]
    unfold streamSize;omega
  have yes : layout xs.length = true := decide_eq_true (Nat.le_of_not_lt short)
  rw [yes,ite_eq_right short]
  have trained := (overhead (Training.book xs) xs).2
  have lower := (overhead b xs).1
  unfold streamSize at trained lower;omega

theorem coded_quote (hdr : HeaderSpec h raw) (coded : 2 ≤ h.kind)
    (num : Nat) (paid : num + (packStreams b h.four xs).length = h.packed)
    (eq : xs.length = h.size) :
    quote b num xs ≤ raw.length + (num + (packStreams b h.four xs).length) := by
  obtain ⟨valid,cost⟩ := fields hdr coded
  rw [← paid,← eq] at valid
  rw [← eq] at cost
  exact Nat.add_le_add cost (Nat.add_le_add (Nat.le_refl _) (fee_floor valid))

theorem uniform_store (none : Training.varied xs = false) : (store xs).length ≤ 4 := by
  by_cases long : 1 < xs.length
  · have run := List.eq_replicate_of_mem (l := xs) (a := xs.headD 0)
      (fun x m => by simpa using List.any_eq_false.mp none x m)
    rw [store,ite_eq_left ⟨long,run⟩,List.length_append,List.length_singleton,rawHeader]
    split
    · simp [pack_length]
    split <;> simp [pack_length]
  · have := store_size xs;omega

theorem freshBound (old : Option Book) (many : Training.varied xs) (hdr : HeaderSpec h raw)
    (kind : h.kind = 2) (book : BookSpec b desc) {bits : Bytes}
    (spec : Streams h b xs bits) (size : (desc ++ bits).length = h.packed) :
    (adaptive old xs).size ≤ (raw ++ (desc ++ bits)).length + gap xs.length := by
  have len := spec.length
  obtain ⟨live,rfl⟩ := spec.canonical
  rw [List.length_append] at size
  have lower := coded_quote hdr (by omega) _ size len
  have le := newGap many book live
  rw [fresh_price old many,List.length_append,List.length_append];omega

theorem oldBound (hdr : HeaderSpec h raw) (kind : h.kind = 3) (depth : b.depth ≤ 11)
    {bits : Bytes} (spec : Streams h b xs bits) (size : bits.length = h.packed) :
    (adaptive (some b) xs).size ≤ (raw ++ bits).length := by
  have len := spec.length
  obtain ⟨live,rfl⟩ := spec.canonical
  have lower := coded_quote (b := b) hdr (by omega) 0 (by rw [Nat.zero_add];exact size) len
  apply Nat.le_trans (no_regress ..)
  rw [reuse_price depth live,List.length_append];omega

/-- Additive bound over the entire literal grammar, for the same input
    and incoming tree. It does not charge for downstream tree reuse. -/
theorem regret {next : Option Book} (cap : xs.length ≤ 131072)
    (depth : ∀ b, old = some b → b.depth ≤ 11)
    (alternative : Section old xs next raw) :
    (adaptive old xs).size ≤ raw.length + gap xs.length := by
  have safe := (adaptive_ok cap old).2.2
  have slack : 106 ≤ gap xs.length := by unfold gap;split <;> omega
  by_cases many : Training.varied xs = true
  · cases alternative with
    | @block h header data out next hdr size rival =>
      cases rival with
      | raw _ _ =>
        have := store_size xs
        rw [List.length_append];omega
      | @run x _ =>
        obtain ⟨i,a,j,c,ne⟩ := Training.distinct many
        simp [Training.events] at a c
        omega
      | fresh kind valid streams => exact freshBound old many hdr kind valid streams size
      | @reuse book _ _ kind prior streams =>
        have bound := depth _ prior
        subst old
        exact Nat.le_add_right_of_le (oldBound hdr kind bound streams size)
  · have := uniform_store (Bool.eq_false_iff.mpr many)
    omega

end RCompress.Zstd.Literals
