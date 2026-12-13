import RCompress.Formats.Deflate.Control

namespace RCompress.Deflate.Live
open Wire LZ RCompress.Deflate.Dynamic

variable {rule : Rule} {pos n : Nat} {last : Bool} {c : Codes} {bs body tail : Bits}
  {ts xs ys : List Token} {out : Bytes}

theorem emit_bytes
    (rest : Path rule (pos+(unpack out).length) (finish last) tail ys) :
    Path rule pos (bytes last out.length) (unpack out++tail) (out.map Token.lit++ys) := by
  induction out generalizing pos with
  | nil => exact rest
  | cons x out ih =>
    rw [List.length_cons,bytes,unpack_cons,List.append_assoc,List.map_cons,List.cons_append]
    apply Path.push (s := .plain last out.length) (u := ⟨bytes last out.length,some (.lit x)⟩) (front := octet x)
      (ys := out.map Token.lit++ys) (tail := unpack out++tail) ⟨x,rfl,rfl⟩
    apply ih
    rw [unpack_cons,List.length_append,← Nat.add_assoc] at rest
    exact rest

theorem read_bytes (path : Path rule pos (bytes last n) bs ts) :
    ∃ out rest ys, out.length = n ∧ Path rule (pos+(unpack out).length) (finish last) rest ys ∧
      bs = unpack out++rest ∧ ts = out.map Token.lit++ys := by
  induction n generalizing pos bs ts with
  | zero => exact ⟨[],bs,ts,rfl,path,rfl,rfl⟩
  | succ n ih =>
    rw [bytes] at path
    obtain ⟨a,front,r,us,step,later,rfl,rfl⟩ := path.inv rfl
    obtain ⟨x,rfl,eq⟩ := step
    cases eq
    obtain ⟨out,rest,ys,len,valid,rfl,rfl⟩ := ih later
    refine ⟨x::out,rest,ys,by simp [len],?_,?_,?_⟩
    · rw [unpack_cons,List.length_append,← Nat.add_assoc];exact valid
    · rw [unpack_cons,List.append_assoc]
    · rfl

theorem emit_codes (code : BodySpec c.ll c.dd xs body)
    (rest : Path rule (pos+body.length) (finish last) tail ys) :
    Path rule pos (.codes last c) (body++tail) (xs++ys) := by
  induction code generalizing pos with
  | endCode stop => exact Path.push (u := command last c none) ⟨none,stop,rfl⟩ rest
  | @next t us front parts first _ ih =>
    rw [List.append_assoc,List.cons_append]
    rw [List.length_append,← Nat.add_assoc] at rest
    exact Path.push (u := command last c (some t)) ⟨some t,first,rfl⟩ (ih rest)

theorem read_codes (pos : Nat) (bs : Bits) (ts : List Token)
    (path : Path rule pos (.codes last c) bs ts) :
    ∃ body tail xs ys, BodySpec c.ll c.dd xs body ∧
      Path rule (pos+body.length) (finish last) tail ys ∧ bs = body++tail ∧ ts = xs++ys := by
  obtain ⟨a,front,r,us,step,later,split,eq⟩ := path.inv rfl
  have posHead := (step_bound step).2.1
  have shorter : r.length < bs.length := by rw [split,List.length_append];omega
  obtain ⟨t,valid,matchA⟩ := step
  cases matchA
  cases t with
  | none => exact ⟨front,r,[],us,.endCode valid,later,split,eq⟩
  | some t =>
    obtain ⟨b,rem,xs,ys,body,after,br,tr⟩ := read_codes (pos+front.length) r us later
    refine ⟨front++b,rem,t::xs,ys,.next valid body,?_,?_,?_⟩
    · rw [List.length_append,← Nat.add_assoc];exact after
    · rw [split,br,List.append_assoc]
    · rw [eq,tr];rfl
termination_by bs.length
decreasing_by assumption

end RCompress.Deflate.Live
