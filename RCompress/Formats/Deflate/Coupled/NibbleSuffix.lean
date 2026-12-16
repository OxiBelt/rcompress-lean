import RCompress.Formats.Deflate.Coupled.NibblePrefix

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

theorem total (a : Window) (bs : Bytes) :
    ∃ xs front rest, Spells a xs front ∧ bs ++ [fuse 15 0] = front ++ rest := by
  induction bs with
  | nil => exact ⟨[],_,[],.stop (q := 0) (by decide),rfl⟩
  | cons u us ih =>
    have l : first u < 16 := range _
    have r : second u < 16 := range _
    by_cases stop : first u = 15
    · exact ⟨[],_,_,.stop r,by rw [← stop,join];rfl⟩
    have x := undo (a := a) (d := first u) (by omega)
    by_cases last : second u = 15
    · exact ⟨_,_,_,.last x.1,by rw [x.2,← last,join];rfl⟩
    have y := undo (a := a) (d := second u) (by omega)
    obtain ⟨xs,front,rest,spells,eq⟩ := ih
    refine ⟨_,_,rest,.next x.1 y.1 spells,?_⟩
    simp only [List.cons_append,lane,x.2,y.2,join,eq]

/-- Extend the supplied bytes with a single end marker. Any preceding
    successful read must survive this extension, including its suffix. -/
theorem recognized {a : Window} {bs xs rest : Bytes} {k w : Nat} {hist : Bytes} :
    readStream .complete w hist k (lead a ++ bs) = some (xs,rest) ↔
      xs.length ≤ k ∧ ∃ front, Spells a xs front ∧ bs = front ++ rest := by
  constructor
  · intro ok
    obtain ⟨lim,v,stream,eq⟩ := stream_iff.mp ok
    obtain ⟨ys,front,more,grammar,extra⟩ := total a bs
    let extended := lead a ++ (bs ++ [fuse 15 0])
    let n := max xs.length ys.length
    have old : readStream .complete w hist n extended = some (xs,rest++[fuse 15 0]) := by
      refine stream_iff.mpr ⟨Nat.le_max_left ..,v,stream,?_⟩
      rw [show extended = (lead a ++ bs) ++ [fuse 15 0] by simp [extended],eq,List.append_assoc]
    have new : readStream .complete w hist n extended = some (ys,more) := by
      refine stream_iff.mpr ⟨Nat.le_max_right ..,_,grammar.stream w hist,?_⟩
      simp [extended,extra]
    rw [old] at new
    cases new
    refine ⟨lim,front,grammar,?_⟩
    rw [← List.append_assoc] at extra
    exact List.append_cancel_right extra
  · rintro ⟨lim,front,spells,rfl⟩
    exact stream_iff.mpr ⟨lim,_,spells.stream w hist,(List.append_assoc ..).symm⟩

end RCompress.Deflate.Coupled.Nibble
