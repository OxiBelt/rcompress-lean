import RCompress.Cost.BatchPrice

namespace RCompress.Deflate.Describe.Finite
open Wire RCompress.Deflate.Dynamic

def describe (rule : Rule) (b : Books) (fields : List Nat) : Option Proposal := do
  let m ← Dynamic.plan b fields
  if m.valid rule ∧ Legal rule b.literals b.distances then
    let q ← plan (prices m) (b.literals++b.distances)
    return ⟨m,q⟩
  else none

variable {rule : Rule} {b : Books} {m : Metadata} {q : Quote}
  {fields : List Nat} {z : Proposal}

theorem linked (hit : plan (prices m) (b.literals++b.distances) = some q) :
    Widths m.alphabet none (b.literals++b.distances) (render m.alphabet q.commands) ∧
    (render m.alphabet q.commands).length = q.price := by
  obtain ⟨valid,len⟩ := (optimal (Number.bounded m 18) _ (small b)).sound _ hit
  obtain ⟨wire,size⟩ := valid.encode (correspond m)
  exact ⟨wire,size.trans len.symm⟩

theorem sound (got : describe rule b fields = some z) :
    HeaderSpec rule b z.bits ∧ z.bits.length = z.length ∧ z.info.fields = fields := by
  obtain ⟨m,h,e⟩ := Option.bind_eq_some_iff.mp got
  rw [Dynamic.plan] at h
  split at h
  next =>
    cases h
    split at e
    next yes =>
      obtain ⟨q,hit,done⟩ := Option.bind_eq_some_iff.mp e
      cases done
      obtain ⟨wire,size⟩ := linked (b := b) hit
      exact ⟨.trees (meta_encoding.mpr ⟨yes.1,rfl⟩) rfl rfl wire yes.2,
        by rw [Proposal.bits,List.length_append,size_meta,size];rfl,rfl⟩
    next => contradiction
  next => contradiction

def estimate (rule : Rule) (b : Books) (fields : List Nat) : Option Nat := do
  let m ← Dynamic.plan b fields
  if m.valid rule ∧ Legal rule b.literals b.distances then
    let k ← price (prices m) (b.literals++b.distances)
    return 14 + 3*m.fields.length + k
  else none

theorem eval (rule : Rule) (b : Books) (fields : List Nat) :
    (describe rule b fields).map Proposal.length = estimate rule b fields := by
  simp only [describe,estimate]
  cases Dynamic.plan b fields with
  | none => rfl
  | some m =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    split
    · rw [← measure]
      cases plan (prices m) (b.literals++b.distances) <;> rfl
    · rfl

theorem unchanged (rule : Rule) (b : Books) (fields : List Nat) :
    estimate rule b fields = (prepare rule b fields).map Proposal.length := by
  simp only [prepare,estimate]
  cases Dynamic.plan b fields with
  | none => rfl
  | some m =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    split
    · rw [quote_eq,exact (Number.bounded m 18) (small b)]
      cases solve (prices m) (b.literals++b.distances) <;> rfl
    · rfl

end RCompress.Deflate.Describe.Finite
