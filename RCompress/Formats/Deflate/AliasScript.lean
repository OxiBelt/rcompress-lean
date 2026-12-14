import RCompress.Formats.Deflate.AliasRecord

namespace RCompress.Deflate.Variant
open Wire LZ

def atoms (rs : List Record) := rs.flatMap Record.atoms

inductive Script (rule : Dynamic.Rule) : Nat → List Record → Bits → Prop where
  | last {pos r x} : Section rule pos true r x → Script rule pos [r] x
  | more {pos r rs x y} : Section rule pos false r x →
      Script rule (pos+x.length) rs y → Script rule pos (r::rs) (x++y)

def scan (rule : Dynamic.Rule) (pos k : Nat) : Nat → Reader (List Record)
  | 0,_ => none
  | fuel+1,bits => do
    let (last,r,tail) ← parseOne rule pos k bits
    if last then return ([r],tail)
    let used := bits.length-tail.length
    let (rs,rest) ← scan rule (pos+used) (k-r.atoms.length) fuel tail
    return (r::rs,rest)

variable {rule : Dynamic.Rule} {pos fuel k : Nat} {rs : List Record} {bs tail : Bits}

theorem cost (ok : Script rule pos rs bs) :
    3*rs.length ≤ bs.length ∧ rs ≠ [] ∧ (atoms rs).length < bs.length := by
  induction ok with
  | last first =>
    have := first.bounds
    simp [atoms];omega
  | more first _ ih =>
    have := first.bounds
    simp [atoms] at *;omega

theorem one (r : Record) : atoms [r] = r.atoms := by simp [atoms]
theorem append (r : Record) (rs : List Record) : atoms (r::rs) = r.atoms++atoms rs := rfl

theorem scan_sound (got : scan rule pos k fuel bs = some (rs,tail)) :
    rs.length ≤ fuel ∧ (atoms rs).length ≤ k ∧
    ∃ data, Script rule pos rs data ∧ bs = data++tail := by
  induction fuel generalizing pos k bs rs with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at got
    obtain ⟨⟨last,r,left⟩,head,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨bound,front,h,rfl⟩ := consumed head
    cases last with
    | true =>
      simp only [↓reduceIte,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at more
      obtain ⟨rfl,rfl⟩ := more
      exact ⟨by simp,by rwa [one],_,.last h,rfl⟩
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,List.length_append,Nat.add_sub_cancel] at more
      obtain ⟨⟨_,_⟩,rest,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      obtain ⟨fit,budget,_,next,rfl⟩ := ih rest
      exact ⟨Nat.succ_le_succ fit,by simp only [append,List.length_append];omega,
        _,.more h next,(List.append_assoc ..).symm⟩

theorem scan_complete (ok : Script rule pos rs bs) (room : (atoms rs).length ≤ k)
    (enough : rs.length ≤ fuel) (tail : Bits) :
    scan rule pos k fuel (bs++tail) = some (rs,tail) := by
  induction ok generalizing k fuel with
  | last first =>
    rw [one] at room
    cases fuel with
    | zero => contradiction
    | succ n => rw [scan,given first room];rfl
  | @more pos r rs x y head _ ih =>
    rw [append,List.length_append] at room
    cases fuel with
    | zero => contradiction
    | succ n =>
      have later := ih (k := k-r.atoms.length) (by omega) (Nat.le_of_succ_le_succ enough)
      rw [List.append_assoc,scan,given head (k := k) (by omega)]
      simp only [Option.bind_eq_bind,Option.bind_some,Bool.false_eq_true,↓reduceIte,
        List.length_append,Nat.add_sub_cancel,later,Option.pure_def]

end RCompress.Deflate.Variant
