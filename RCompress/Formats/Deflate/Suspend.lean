import RCompress.Formats.Deflate.WirePath

namespace RCompress.Deflate.Live
open LZ Wire RCompress.Deflate.Dynamic

/-- A fragment ending exactly at a transition boundary. Its effect
    on the cursor and token sequence is independent of any suffix. -/
def Goes (rule : Rule) (pos : Nat) (s t : Mode) (bs : Bits) (ts : List Token) :=
  ∀ rest, (parser rule).drain (atBit pos s) (bs++rest) =
    Machine.Batch.prepend ts ((parser rule).drain (atBit (pos+bs.length) t) rest)

variable {rule : Rule} {pos : Nat} {s t u : Mode} {bs tail : Bits} {ts ys : List Token}
  {last : Bool} {c : Codes} {b : Books}

theorem Goes.trans (x : Goes rule pos s t bs ts) (y : Goes rule (pos+bs.length) t u tail ys) :
    Goes rule pos s u (bs++tail) (ts++ys) := by
  intro rest
  rw [List.append_assoc,x,y,List.length_append,← Nat.add_assoc]
  simp [Machine.Batch.prepend,List.append_assoc]

theorem hop {a : Action Mode Token} (take : Takes rule (pos%8) s a bs) :
    Goes rule pos s a.next bs a.emit.toList := by
  intro rest
  have step : (parser rule).takes (atBit pos s) (move (pos%8) bs.length a) bs := ⟨a,take,rfl⟩
  have read := ((parser rule).exact (atBit pos s) (bs++rest) _ rest).mpr ⟨bs,step,rfl⟩
  rw [Machine.one read]
  simp only [move,place]

theorem Goes.entry {e : Entry} (start : Begins (pos%8) e bs) :
    Goes rule pos .entry (opened e) bs [] :=
  hop (a := ⟨opened e,none⟩) ⟨e,start,rfl⟩

theorem Goes.finished (path : Goes rule pos s t bs ts) :
    (parser rule).drain (atBit pos s) bs = ⟨atBit (pos+bs.length) t,[],ts⟩ := by
  have none : (parser rule).read (atBit (pos+bs.length) t) [] = none := by
    cases hit : (parser rule).read (atBit (pos+bs.length) t) [] with
    | none => rfl
    | some v =>
      obtain ⟨a,r⟩ := v
      have := Machine.shrink hit;contradiction
  have eq := path []
  simpa [Machine.no_read none,Machine.Batch.prepend] using eq

theorem code_fragment (pos : Nat) (last : Bool) (ok : BodySpec c.ll c.dd ts bs) :
    Goes rule pos (.codes last c) (finish last) bs ts := by
  induction ok generalizing pos with
  | endCode stop => exact hop (a := command last c none) ⟨none,stop,rfl⟩
  | @next x rest front body first _ ih =>
    exact (hop (s := .codes last c) (pos := pos) (rule := rule) (bs := front)
      (a := command last c (some x)) ⟨some x,first,rfl⟩).trans (ih _)

theorem width_fragment (s : Growth) (pos : Nat) (bs : Bits) (last : Bool) (nonzero : 0 < s.left)
    (data : s.Rest rule b bs) :
    Goes rule pos (.lengths last s) (.codes last (dynamic b)) bs [] := by
  obtain ⟨z,more,valid,limit,rfl,left⟩ := Growth.peel nonzero data
  have size := z.positive
  have smaller : (s.add z).left < s.left := by simp only [Growth.add];omega
  by_cases endAt : (s.add z).left = 0
  · obtain ⟨rfl,book⟩ := (Growth.empty_iff endAt).mp left
    rw [List.append_nil]
    refine hop (a := ⟨.codes last (dynamic b),none⟩)
      ⟨z,⟨valid,rfl⟩,progress.mpr ⟨limit,rfl,?_⟩⟩
    simp [after,endAt,book]
  · have next := width_fragment (s.add z) (pos+(z.bits s.book).length) more last (by omega) left
    have step : Takes rule (pos%8) (.lengths last s) ⟨.lengths last (s.add z),none⟩
        (z.bits s.book) := ⟨z,⟨valid,rfl⟩,progress.mpr ⟨limit,rfl,by simp [after,endAt]⟩⟩
    exact (hop (pos := pos) step).trans next
termination_by s.left
decreasing_by assumption

theorem tree_fragment (pos : Nat) (last : Bool) (header : HeaderSpec rule b bs) :
    Goes rule pos .entry (.codes last (dynamic b)) (last::false::true::bs) [] := by
  obtain ⟨counts,m,fields,runs,spec,widths,rfl⟩ := header_split header
  let front := [last,false,true]++counts.bits
  let atFields := pos+front.length
  have enter : Goes rule pos .entry (.fields last counts) front [] :=
    .entry (e := .fields last counts) (.counts last counts)
  have field : Takes rule (atFields%8) (.fields last counts) ⟨.lengths last (.start m),none⟩ fields :=
    ⟨_,spec,rfl⟩
  have tail := width_fragment (.start m) (atFields+fields.length) runs last
    (Growth.initial spec.1).2 widths
  simpa only [front,List.cons_append,List.nil_append,Option.toList_none] using
    enter.trans ((hop (pos := atFields) field).trans tail)

end RCompress.Deflate.Live
