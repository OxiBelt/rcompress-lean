import RCompress.Cost.StageCharge

namespace RCompress.Wire.Script

variable {ι α : Type} {R : ι → Type} {n k cap : Nat} {s : Script R α} {g : Grammar α}
  {x : α} {word start : Bits}

def whole (g : Grammar α) : Script (fun _ : Unit => α) α := read (i := ()) g

theorem whole_model (ok : g.Bounded cap) : Models cap 1 (whole g) g := read_ok ok

theorem prefixMiss (ok : g.accepts x word) (pre : start <+: word)
    (lt : start.length < word.length) : g.run start = none := by
  have h := (Grammar.delayed ok _ lt).1
  obtain ⟨r,rfl⟩ := pre
  rwa [List.take_left] at h

theorem bills (short : g.Bounded cap) (ok : g.accepts x word) (xs : List Bits) (a : Stats)
    (pre : start++xs.flatten <+: word) (lo : start.length + xs.flatten.length < word.length) :
    (xs.foldl (Trial.add cap) ⟨.pause (whole g) start,a⟩).stats.saved =
      a.saved + fees word.length start.length xs := by
  induction xs generalizing a start with
  | nil => rfl
  | cons b xs ih =>
    rw [List.flatten_cons,← List.append_assoc] at pre
    rw [List.flatten_cons,List.length_append] at lo
    have sub : start++b <+: word := by
      obtain ⟨r,eq⟩ := pre;exact ⟨xs.flatten++r,by rwa [← List.append_assoc]⟩
    have small : (start++b).length < word.length := by rw [List.length_append];omega
    have miss := prefixMiss ok sub small
    have clip := Nat.lt_of_lt_of_le small (short _ _ ok)
    have cut : Trial.add cap ⟨.pause (whole g) start,a⟩ b =
        ⟨.pause (whole g) (start++b),a.cut (start++b).length⟩ := by
      simp only [Trial.add,whole,read,scan,miss,clip,↓reduceIte]
    rw [List.foldl_cons,cut,ih _ pre (by rw [List.length_append];omega),fees,
      Stats.cut,Stats.miss,List.length_append,Nat.min_eq_right (by omega)]
    exact Nat.add_assoc ..

theorem whole_price (short : g.Bounded cap) (xs : List Bits) (last : Bits)
    (pos : 0 < last.length) (ok : g.accepts x (xs.flatten++last)) :
    (drive cap (whole g) (xs++[last])).stats.saved = fees (xs.flatten++last).length 0 xs := by
  have pre : ([] : Bits)++xs.flatten <+: xs.flatten++last := ⟨last,rfl⟩
  have cost := bills short ok xs {} pre (by simp [pos])
  have hit := (whole_model short).refines (xs++[last])
  have found := Grammar.run_append _ ok []
  rw [List.append_nil] at found
  simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,found] at hit
  rw [startAt] at hit ⊢
  let before := xs.foldl (Trial.add cap) (dry (whole g))
  have empty : (before.add cap last).left = 0 := by
    change (before.add cap last).result = some (x,[]) at hit
    rw [Trial.result] at hit;rw [Trial.left]
    cases eq : (before.add cap last).event <;> rw [eq] at hit <;> first | rfl | contradiction
  rw [(before.posts cap last).1,empty,Nat.add_zero]
  exact cost.trans (Nat.zero_add _)

theorem fees_le (n : Nat) (xs : List Bits) {a b : Nat} (ok : a+xs.flatten.length ≤ b) :
    fees n a xs ≤ fees b a xs ∧ (n < a+xs.flatten.length → xs ≠ [] → fees n a xs < fees b a xs) := by
  induction xs generalizing a with
  | nil => exact ⟨Nat.le_refl _,fun _ no => (no rfl).elim⟩
  | cons x xs ih =>
    rw [List.flatten_cons,List.length_append] at ok ⊢
    obtain ⟨le,lt⟩ := ih (a := a+x.length) (by omega)
    rw [fees,fees,Nat.min_eq_right (by omega : a+x.length ≤ b)]
    constructor
    · omega
    · intro low _
      by_cases empty : xs = []
      · subst xs;simp only [List.flatten_nil,List.length_nil] at low;omega
      · have := lt (by omega) empty;omega

theorem Models.vsWhole (model : Models n k s g) (short : g.Bounded cap)
    (xs : List Bits) (last : Bits) (pos : 0 < last.length)
    (ok : g.accepts x (xs.flatten++last)) :
    let a := (Script.drive n s (xs++[last])).stats.saved
    let b := (Script.drive cap (whole g) (xs++[last])).stats.saved
    a ≤ b ∧ (n ≤ xs.flatten.length → 0 < n → a < b) := by
  have hit := Grammar.run_append _ ok []
  rw [List.append_nil] at hit
  have cost := model.price hit
  obtain ⟨le,lt⟩ := fees_le (n-1) xs (a := 0) (b := (xs.flatten++last).length) (by simp)
  rw [whole_price short xs last pos ok]
  exact ⟨Nat.le_trans cost le,fun enough p => Nat.lt_of_le_of_lt cost
    (lt (by omega) (by intro e;subst xs;simp at enough;omega))⟩

end RCompress.Wire.Script
