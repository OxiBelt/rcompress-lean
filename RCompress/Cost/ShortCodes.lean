import RCompress.Cost.LiveBounds

namespace RCompress.Wire.Alphabet

variable {a : Alphabet} {i j k : Nat}

theorem common (u : a.active i) (v : a.active j) {suffix : Bits}
    (same : a.word i ++ suffix = a.word j) : i = j := by
  have read := a.parse_word u suffix
  rw [same] at read
  have other := a.parse_word v []
  rw [List.append_nil] at other
  exact congrArg Prod.fst (Option.some.inj (read.symm.trans other))

theorem singleton (bits : Bits) (n : bits.length = 1) : ∃ b, bits = [b] := by
  cases bits with
  | nil => contradiction
  | cons b bs =>
    simp at n;subst bs;exact ⟨_,rfl⟩

theorem third (x : a.active i) (y : a.active j) (z : a.active k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (short : (a.word i).length = 1) : (a.word j).length ≠ 1 := by
  intro one
  obtain ⟨u,ui⟩ := singleton _ short
  obtain ⟨v,vj⟩ := singleton _ one
  have ne : u ≠ v := by
    intro same
    exact ij (common x y (suffix := []) (by rw [ui,vj,same];rfl))
  have pos := a.progress z
  cases eq : a.word k with
  | nil => rw [eq] at pos;contradiction
  | cons b bs =>
    by_cases left : b = u
    · exact ik (common x z (suffix := bs) (by rw [ui,eq,left];rfl))
    have right : b = v := by cases b <;> cases u <;> cases v <;> simp_all
    exact jk (common y z (suffix := bs) (by rw [vj,eq,right];rfl))

end RCompress.Wire.Alphabet

namespace RCompress.Deflate.Live
open Wire LZ RCompress.Deflate.Dynamic

def One : Mode → Prop
  | .codes _ c => ∃ x : UInt8, c.ll.active x.toNat ∧ (c.ll.word x.toNat).length = 1
  | _ => False

def Weight (mode : Mode) (a : Action Mode Token) (n : Nat) : Prop :=
  match a.emit with
  | none => True
  | some (.lit _) => n = 1 → One mode ∧ One a.next
  | some (.copy _ k) => k ≤ 258 ∧ 2 ≤ n ∧ (n = 2 → ¬One mode ∧ ¬One a.next)

variable {rule : Rule} {pos : Nat} {last : Bool} {c : Codes} {bs : Bits} {t : Item}

theorem end_active (ok : Sane rule (.codes last c)) : c.ll.active 256 := by
  rcases ok with rfl|⟨b,rfl,_,_,legal⟩
  · change 256 < 288;decide
  · exact legal.1

theorem item_weight (safe : Sane rule (.codes last c)) (h : ItemSpec c.ll c.dd t bs) :
    Weight (.codes last c) (command last c t) bs.length := by
  obtain ⟨ok,rfl⟩ := item_encoding.mp h
  match t with
  | none => trivial
  | some (.lit b) =>
    intro one
    exact ⟨⟨b,ok,one⟩,⟨b,ok,one⟩⟩
  | some (.copy d n) =>
    obtain ⟨lo,hi,_,_,len,dist⟩ := ok
    have lp := c.ll.progress len
    have dp := c.dd.progress dist
    simp only [Weight,command,emit,List.length_append]
    refine ⟨hi,by omega,?_⟩
    intro eq
    have no : ¬ One (.codes last c) := by
      rintro ⟨x,use,short⟩
      have lim := (length_range lo hi).1
      have := x.toNat_lt
      exact Alphabet.third use len (end_active safe) (by omega) (by omega) (by omega) short (by omega)
    exact ⟨no,no⟩

theorem weight {s : Mode} {a : Action Mode Token}
    (safe : Sane rule s) (ok : Takes rule pos s a bs) : Weight s a bs.length := by
  cases s with
  | endOfStream => exact False.elim ok
  | entry => obtain ⟨_,_,eq⟩ := ok;cases eq;trivial
  | fields => obtain ⟨_,_,eq⟩ := ok;cases eq;trivial
  | plain => obtain ⟨x,rfl,eq⟩ := ok;cases eq;intro h;rw [octet_length] at h;contradiction
  | lengths =>
    obtain ⟨_,_,hit⟩ := ok
    rw [Weight,(progress.mp hit).2.1]
    trivial
  | codes =>
    obtain ⟨u,spec,eq⟩ := ok
    cases eq
    exact item_weight safe spec

end RCompress.Deflate.Live
