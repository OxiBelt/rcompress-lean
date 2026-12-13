import RCompress.Spec.ProfileSteps

namespace RCompress.Brotli.Resume.Profile
open Wire

variable {p : Profile} {ctx : ContextTables} {src : Sources} {ext : Bool} {bs rest extra : Bits}
  {s t : Stage} {xs out : Bytes} {k : Nat}

theorem persists (hit : p.next s bs = some (t,rest)) (size : extra.length%8 = 0) :
    p.next s (bs ++ extra) = some (t,rest ++ extra) := by
  obtain ⟨read,ok⟩ := p.agrees.mp hit
  exact p.agrees.mpr ⟨read_append read size,ok⟩

theorem append (p : Profile) (k : Nat) (s : Stage) (bs : Bits) (size : extra.length%8 = 0) :
    p.visit k s (bs ++ extra) =
      p.visit k (p.visit k s bs).stage ((p.visit k s bs).suffix ++ extra) := by
  cases hit : p.next s bs with
  | none => rw [pause hit]
  | some pair =>
    obtain ⟨t,r⟩ := pair
    by_cases gate : t.demand ≤ k ∧ moves s t bs r
    · have ok : moves s t (bs ++ extra) (r ++ extra) = true := by
        have := moves_iff.mp gate.2
        rw [moves_iff,List.length_append,List.length_append]
        omega
      rw [advance hit,ite_eq_left gate,advance (persists hit size),ite_eq_left ⟨gate.1,ok⟩]
      exact append p k t r size
    · rw [advance hit,ite_eq_right gate]
termination_by (k-s.produced+bs.length,s.rank)
decreasing_by exact shorter (p.agrees.mp hit).1 gate.1 gate.2

def feed (p : Profile) (k : Nat) (c : Cursor) (input : Bytes) : Cursor :=
  p.visit k c.stage (c.suffix ++ unpack input)

def decode (p : Profile) (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat) (xs : Bytes) :=
  (p.feed k (start ctx src ext) xs).finish

def Valid (p : Profile) (ctx : ContextTables) (src : Sources) (ext : Bool) (xs out : Bytes) :=
  ∃ h bits, p.Path 0 (.start ctx src ext) h bits ∧ out = h.bytes.toList ∧ unpack xs = align bits

theorem decode_iff : p.decode ctx src ext k xs = some out ↔
    out.length ≤ k ∧ p.Valid ctx src ext xs out := by
  have aligned : (0+(unpack xs).length)%8 = 0 := by simp
  rw [decode,end_iff]
  change (∃ h r, p.visit k (.start ctx src ext) (unpack xs) = ⟨.done h,r⟩ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨h,r,hit,⟨lt,zero⟩,rfl⟩
    obtain ⟨bound,front,run,raw⟩ := success (Nat.zero_le _) aligned hit
    have len := congrArg List.length raw
    rw [unpack_length,List.length_append] at len
    exact ⟨by simpa using bound,_,_,run,rfl,by
      rw [align,show padding front.length = r.length by unfold padding;omega,← zero,raw]⟩
  · rintro ⟨budget,h,bits,run,rfl,word⟩
    let r := List.replicate (padding bits.length) false
    have len : r.length = padding bits.length := List.length_replicate
    have eq : unpack xs = bits++r := word
    rw [eq] at aligned ⊢
    exact ⟨h,r,run.complete (by simpa using budget) r aligned,
      ⟨by rw [len];exact Nat.mod_lt _ (by decide),by rw [len]⟩,rfl⟩

theorem preserved (hit : p.decode ctx src ext k xs = some out) :
    Brotli.decode ctx src ext k xs = some out := by
  obtain ⟨bound,h,bits,path,eq,wire⟩ := decode_iff.mp hit
  exact Brotli.decode_iff.mpr ⟨bound,stream_iff.mpr ⟨h,bits,path.full,eq,wire⟩⟩

theorem packets (p : Profile) (k : Nat) (c : Cursor) (first : Bytes) (parts : List Bytes) :
    parts.foldl (p.feed k) (p.feed k c first) = p.feed k c (first ++ parts.flatten) := by
  induction parts generalizing first with
  | nil => simp
  | cons x xs ih =>
    have join : p.feed k (p.feed k c first) x = p.feed k c (first ++ x) := by
      rw [feed,feed,feed,unpack_append,← List.append_assoc]
      exact (p.append _ _ _ (by simp : (unpack x).length%8 = 0)).symm
    rw [List.foldl_cons,join,ih,List.flatten_cons,List.append_assoc]

end RCompress.Brotli.Resume.Profile
