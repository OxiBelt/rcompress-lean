import RCompress.Formats.Deflate.UnitBlock

namespace RCompress.Deflate.Live
open Wire LZ RCompress.Deflate.Dynamic

variable {rule : Rule} {pos : Nat} {bs : Bits} {ts : List Token}

theorem opening (path : Path rule pos .entry bs ts) :
    ∃ e front tail, Begins (pos%8) e front ∧ Path rule (pos+front.length) (opened e) tail ts ∧
      bs = front++tail := by
  obtain ⟨a,front,tail,xs,step,rest,rfl,rfl⟩ := path.inv rfl
  obtain ⟨e,take,ok⟩ := step
  cases ok
  exact ⟨e,_,_,take,rest,rfl⟩

theorem read_block (path : Path rule pos .entry bs ts) :
    ∃ last x y a b, UnitBlock rule pos last a x ∧
      Path rule (pos+x.length) (finish last) y b ∧ bs = x++y ∧ ts = a++b := by
  obtain ⟨e,front,tail,start,next,rfl⟩ := opening path
  cases start with
  | @plain last gap len check n inv pad length inverse sum =>
    obtain ⟨out,rest,ys,eq,later,rfl,rfl⟩ := read_bytes (n := n) (last := last) next
    subst n
    have legal : Stored.Spec (padding (pos+3)) out (gap++len++check++unpack out) :=
      .block (pad.trans (phase _)) length inverse sum
    refine ⟨last,_,rest,_,ys,.stored legal,?_,?_,rfl⟩
    · have same : pos+(last::false::false::(gap++len++check++unpack out)).length =
          pos+(last::false::false::(gap++len++check)).length+(unpack out).length := by simp;omega
      rw [same];exact later
    · simp [List.append_assoc]
  | fixed last =>
    obtain ⟨body,rest,xs,ys,b,cont,rfl,rfl⟩ :=
      read_codes (c := fixed) (last := last) _ _ _ next
    refine ⟨last,_,rest,xs,ys,.fixed b,?_,rfl,rfl⟩
    rw [show pos+(last::true::false::body).length =
      pos+[last,true,false].length+body.length by simp;omega];exact cont
  | counts last c =>
    obtain ⟨b,fields,items,head,coded,rfl⟩ := read_fields (c := c) (last := last) next
    obtain ⟨body,rest,xs,ys,tokens,cont,rfl,rfl⟩ := read_codes _ _ _ coded
    refine ⟨last,_,rest,xs,ys,.dynamic head tokens,?_,?_,rfl⟩
    · rw [show pos+(last::false::true::((c.bits++fields)++body)).length =
        pos+(last::false::true::c.bits).length+fields.length+body.length by simp;omega]
      exact cont
    · simp [List.append_assoc]

end RCompress.Deflate.Live
