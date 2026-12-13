import RCompress.Formats.Deflate.WidthPath

namespace RCompress.Deflate.Live
open Wire LZ RCompress.Deflate.Dynamic

variable {rule : Rule} {last : Bool} {c : Counts} {m : Metadata}
  {pos : Nat} {bs fields runs : Bits} {b : Books} {ts : List Token}

theorem header_join (front : Describes rule c m fields)
    (later : (Growth.start m).Rest rule b runs) :
    HeaderSpec rule b (c.bits++(fields++runs)) := by
  obtain ⟨ws,size,valid,got⟩ := later
  have len : ws.length = m.literals+m.distances := size
  change make rule m.literals ([]++ws) = some b at got
  rw [List.nil_append] at got
  obtain ⟨l,d,rfl,ok⟩ := (make_iff len).mp got
  rw [← List.append_assoc]
  exact .trees front l d valid ok

theorem header_split (header : HeaderSpec rule b bs) :
    ∃ c m fields widths, Describes rule c m fields ∧
      (Growth.start m).Rest rule b widths ∧ bs = c.bits++(fields++widths) := by
  cases header with
  | @trees m head widths spec l d commands valid =>
    obtain ⟨c,part,rfl,start⟩ := split_meta spec
    have len : (b.literals++b.distances).length = m.literals + m.distances := by
      rw [List.length_append,l,d]
    refine ⟨c,m,part,widths,start,⟨_,len,commands,?_⟩,List.append_assoc ..⟩
    exact (make_iff len).mpr ⟨l,d,rfl,valid⟩

theorem emit_fields (front : Describes rule c m fields)
    (commands : (Growth.start m).Rest rule b runs) {tail : Bits}
    (next : Path rule (pos+(fields++runs).length) (.codes last (dynamic b)) tail ts) :
    Path rule pos (.fields last c) ((fields++runs)++tail) ts := by
  rw [List.append_assoc]
  have live := (Growth.initial front.1).2
  rw [List.length_append,← Nat.add_assoc] at next
  exact Path.push (u := ⟨.lengths last (.start m),none⟩) (ys := ts)
    ⟨m,front,rfl⟩ (emit_widths _ _ _ _ live commands next)

theorem read_fields (h : Path rule pos (.fields last c) bs ts) :
    ∃ b fields tail, HeaderSpec rule b (c.bits++fields) ∧
      Path rule (pos+fields.length) (.codes last (dynamic b)) tail ts ∧ bs = fields++tail := by
  obtain ⟨a,front,body,us,take,path,rfl,rfl⟩ := h.inv rfl
  obtain ⟨m,spec,eq⟩ := take
  cases eq
  obtain ⟨b,bits,tail,head,next,rfl⟩ := read_widths (.start m) _ _ path
  refine ⟨b,_,tail,header_join spec head,?_,(List.append_assoc ..).symm⟩
  rw [List.length_append,← Nat.add_assoc]
  exact next

end RCompress.Deflate.Live
