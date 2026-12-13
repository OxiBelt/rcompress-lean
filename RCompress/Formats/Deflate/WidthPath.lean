import RCompress.Formats.Deflate.Control

namespace RCompress.Deflate.Live
open LZ Wire RCompress.Deflate.Dynamic

variable {rule : Rule} {last : Bool} {s : Growth} {r : Run} {next : Action Mode Token}
  {pos : Nat} {bs : Bits} {b : Books} {ts : List Token}

theorem progress : run rule last s r = some next ↔
    r.count ≤ s.left ∧ next.emit = none ∧ after rule last (s.add r) = some next.next := by
  rw [run]
  cases next with
  | mk mode token =>
    split
    next yes =>
      cases after rule last (s.add r) <;> simp [yes,eq_comm (a := token),and_comm]
    next no => simp [no]

theorem emit_widths (s : Growth) (pos : Nat) (bs tail : Bits) (nonzero : 0 < s.left)
    (data : s.Rest rule b bs) (rest : Path rule (pos+bs.length) (.codes last (dynamic b)) tail ts) :
    Path rule pos (.lengths last s) (bs++tail) ts := by
  obtain ⟨z,more,valid,limit,rfl,left⟩ := Growth.peel nonzero data
  have size := z.positive
  have smaller : (s.add z).left < s.left := by simp only [Growth.add];omega
  rw [List.append_assoc]
  rw [List.length_append,← Nat.add_assoc] at rest
  by_cases endAt : (s.add z).left = 0
  · obtain ⟨rfl,book⟩ := (Growth.empty_iff endAt).mp left
    simp only [List.nil_append,List.length_nil,Nat.add_zero] at *
    refine Path.push (u := ⟨.codes last (dynamic b),none⟩) (ys := ts)
      ⟨z,⟨valid,rfl⟩,progress.mpr ⟨limit,rfl,?_⟩⟩ rest
    simp [after,endAt,book]
  · have later := emit_widths (s.add z) (pos+(z.bits s.book).length) more tail (by omega) left rest
    refine Path.push (u := ⟨.lengths last (s.add z),none⟩) (ys := ts)
      ⟨z,⟨valid,rfl⟩,progress.mpr ⟨limit,rfl,?_⟩⟩ later
    simp [after,endAt]
termination_by s.left
decreasing_by assumption

theorem read_widths (s : Growth) (pos : Nat) (bs : Bits)
    (path : Path rule pos (.lengths last s) bs ts) :
    ∃ b front tail, s.Rest rule b front ∧
      Path rule (pos+front.length) (.codes last (dynamic b)) tail ts ∧ bs = front++tail := by
  obtain ⟨⟨mode,val⟩,field,more,ys,take,next,eq,tokens⟩ := path.inv rfl
  obtain ⟨z,⟨valid,rfl⟩,choice⟩ := take
  obtain ⟨le,empty,go⟩ := progress.mp choice
  change val = none at empty
  subst val
  change ts = [] ++ ys at tokens
  rw [List.nil_append] at tokens
  subst ys
  have size := z.positive
  have smaller : (s.add z).left < s.left := by simp only [Growth.add];omega
  change after rule last (s.add z) = some mode at go
  rw [after] at go
  split at go
  next endAt =>
    obtain ⟨b,done,eqMode⟩ := Option.map_eq_some_iff.mp go
    subst mode
    have rest : Growth.Rest rule (s.add z) b [] := (Growth.empty_iff endAt).mpr ⟨rfl,done⟩
    have head := Growth.extend valid le rest
    rw [List.append_nil] at head
    exact ⟨b,_,more,head,next,eq⟩
  next =>
    cases go
    obtain ⟨b,front,tail,header,body,joined⟩ :=
      read_widths (s.add z) (pos+(z.bits s.book).length) more next
    refine ⟨b,_,tail,Growth.extend valid le header,?_,?_⟩
    · rw [List.length_append,← Nat.add_assoc];exact body
    · rw [eq,joined,List.append_assoc]
termination_by s.left
decreasing_by assumption

end RCompress.Deflate.Live
