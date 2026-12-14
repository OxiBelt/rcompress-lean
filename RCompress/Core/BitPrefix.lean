import RCompress.Core.FlagByte

namespace RCompress.Wire

theorem unpackTake (n : Nat) (bs : Bytes) :
    unpack (bs.take n) = (unpack bs).take (8*n) := by
  by_cases fits : n ≤ bs.length
  · have cap : (unpack (bs.take n)).length = 8*n := by simp [fits]
    have pos := unpack_append (bs.take n) (bs.drop n)
    rw [List.take_append_drop] at pos
    rw [pos,← cap,List.take_left]
  rw [List.take_of_length_le (by omega : bs.length ≤ n)]
  rw [List.take_of_length_le (by rw [unpack_length];omega)]

theorem unpackDrop (n : Nat) (bs : Bytes) :
    unpack (bs.drop n) = (unpack bs).drop (8*n) := by
  by_cases fits : n ≤ bs.length
  · have cap : (unpack (bs.take n)).length = 8*n := by simp [fits]
    have pos := unpack_append (bs.take n) (bs.drop n)
    rw [List.take_append_drop] at pos
    rw [pos,← cap,List.drop_left]
  rw [List.drop_eq_nil_of_le (by omega : bs.length ≤ n)]
  rw [List.drop_eq_nil_of_le (by rw [unpack_length];omega)]
  rfl

theorem resetLength (bs : Bytes) (i : Nat) : (reset bs i).length = bs.length :=
  List.length_modify ..

theorem resetSame {bs : Bytes} {i j : Nat} (ne : i/8 ≠ j) :
    (reset bs i)[j]? = bs[j]? := List.getElem?_modify_ne _ _ ne

theorem resetChanges {bs : Bytes} {i : Nat} (hit : (unpack bs)[i]? = some true) :
    (reset bs i)[i/8]? ≠ bs[i/8]? := by
  intro eq
  have same : reset bs i = bs := by
    apply List.ext_getElem?
    intro j
    by_cases diff : i/8 = j
    · subst j;exact eq
    · exact resetSame diff
  have change := cleared hit
  rw [same] at change
  have := Nat.two_pow_pos i;omega

theorem outside {bs : Bytes} {i : Nat} (hit : (unpack bs)[i]? = some true)
    (j : Nat) : (reset bs i)[j]? ≠ bs[j]? ↔ j = i/8 := by
  by_cases eq : i/8 = j
  · subst j;exact ⟨fun _ => rfl,fun _ => resetChanges hit⟩
  rw [resetSame eq]
  exact ⟨fun h => False.elim (h rfl),fun h => False.elim (eq h.symm)⟩

end RCompress.Wire
