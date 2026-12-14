import RCompress.Formats.Zstd.SequenceNeed

namespace RCompress.Zstd.Footprint

/-- Read from the dictionary end, with distance one at its last byte. -/
def before (seed : Bytes) (d : Nat) := seed[seed.length-d]?

theorem first_byte {dict h frag : Bytes} {n : Nat}
    (useSeed : h.length < n) (nonempty : 0 < frag.length)
    (copy : LZ.Copy (dict ++ h) n frag) :
    before dict (n-h.length) = frag[0]? := by
  have le := copy.2.1
  have e := copy.2.2 0 nonempty
  rw [List.length_append] at le
  rw [List.length_append,List.append_assoc,Nat.add_zero,
    List.getElem?_append_left (by omega)] at e
  unfold before
  rw [show dict.length - (n-h.length) = dict.length + h.length - n by omega]
  exact e.symm

variable {a : Footprint} {c d : Context} {r t u : Repeats} {h pool out out' : Bytes}
  {qs : List Sequence}

/-- The extreme byte is observed. Equality of completed outputs forces
    equality there, even if the two dictionaries have different lengths,
    other differing bytes, or different admissible window boundaries. -/
theorem deepest (got : probe h.length r pool.length qs = some a)
    (run : Executes c r h pool qs out t) (alt : Executes d r h pool qs out' u)
    (equal : out = out') (pos : 0 < a.need.seed) :
    before c.dictionary a.need.seed = before d.dictionary a.need.seed := by
  induction run generalizing a out' with
  | last => cases got; contradiction
  | @next r h lits pool q qs part rest s t size len tr _ n copy _ ih =>
    obtain ⟨v,b,tr',_,_,_,more,rfl⟩ := cons_iff.mp got
    have eq : v = s := Option.some.inj ((resolve_iff.mpr tr').symm.trans (resolve_iff.mpr tr))
    subst v
    rw [List.length_append,len,Nat.add_sub_cancel_left] at more
    generalize e : lits ++ pool = init at alt
    cases alt with
    | @next _ _ lits' pool' _ _ part' rest' s' _ _ len' tr' _ n' copy' tail =>
      have states : s' = s := Option.some.inj ((resolve_iff.mpr tr').symm.trans (resolve_iff.mpr tr))
      subst s'
      obtain ⟨rfl,rfl⟩ := List.append_inj e (by omega)
      obtain ⟨prefixEq,restEq⟩ := List.append_inj equal (by simp only [List.length_append]; omega)
      have partEq := List.append_inj_right prefixEq rfl
      subst part'
      have demand : (first q h.length s b).need.seed =
          max (s.first - (h ++ lits).length) b.need.seed := by
        simp only [first,Need.join,Need.atMatch,List.length_append,len]
        split <;> simp only <;> omega
      rw [demand] at pos ⊢
      rcases Nat.le_total (s.first - (h ++ lits).length) b.need.seed with _ | _
      · rw [Nat.max_eq_right (by omega)]
        exact ih (a := b) (by rwa [List.length_append,List.length_append,len,n]) tail restEq (by omega)
      · rw [Nat.max_eq_left (by omega)]
        rw [List.append_assoc] at copy copy'
        have lo := size.2.1
        rw [first_byte (by omega) (by omega) copy,first_byte (by omega) (by omega) copy']

/-- The window penalty switches direction across direct and dictionary
    matches. The raw maximum distance would overprice the last case
    by any prescribed amount at the level of the sequence relation. -/
theorem opposite :
    probe 4 initial 0 [⟨0,1,3⟩] = some ⟨⟨0,5,4⟩,3,⟨4,1,8⟩⟩ ∧
    probe 3 initial 0 [⟨0,1,3⟩] = some ⟨⟨1,3,4⟩,3,⟨4,1,8⟩⟩ := by
  decide +kernel

theorem unbounded_gap (k : Nat) :
    probe 0 initial 1 [⟨1,k+5,3⟩] =
      some ⟨⟨k+1,1,2⟩,4,⟨k+2,1,4⟩⟩ := by
  have tr : Transition initial 1 (k+5) ⟨k+2,1,4⟩ := .inl ⟨by omega,rfl⟩
  refine cons_iff.mpr ⟨_,_,tr,by simp [sized],by simp,by simp,rfl,?_⟩
  simp [first,Need.atMatch]

end RCompress.Zstd.Footprint
