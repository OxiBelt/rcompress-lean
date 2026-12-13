import RCompress.Core.FieldCursor
import RCompress.Cost.BoundedSize

namespace RCompress.Zstd.FSE.Fields
open Wire

def bound (m : Nat) (c : FieldCursor) : Option (Nat × FieldCursor) := do
  let (x,r) ← c.read m.log2
  if x < cutoff m then return (x,r)
  let (flag,next) ← r.read 1
  return (if flag = 0 then x else x + half m - cutoff m,next)

theorem bound_eq (m : Nat) (c : FieldCursor) :
    (bound m c).map (fun (x,q) => (x,q.stream)) = getBound m c.stream := by
  rw [bound,getBound,← c.read_eq]
  cases c.read m.log2 with
  | none => rfl
  | some p =>
    obtain ⟨x,r⟩ := p
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some];split
    · rfl
    have bit := r.read_eq 1
    cases read : r.read 1 with
    | none =>
      rw [read] at bit
      cases eq : r.stream with
      | nil => rfl
      | cons b bs =>
        rw [eq] at bit;contradiction
    | some pair =>
      obtain ⟨v,next⟩ := pair
      obtain ⟨lo,eq⟩ := FieldCursor.form read
      rw [eq]
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl

variable {n x : Nat} {c d : FieldCursor} {rest : Bits}

theorem found (pos : 0 < n) (hit : bound n c = some (x,d)) :
    BoundedField n x (putBound n x) ∧ c.stream = putBound n x ++ d.stream := by
  have got := bound_eq n c
  rw [hit] at got
  obtain ⟨small,eq⟩ := (getBound_iff pos).mp (show getBound n c.stream = some (x,d.stream) from got.symm)
  exact ⟨(bounded_encoding pos).mpr ⟨small,rfl⟩,eq⟩

theorem progress (hit : bound (n+1) c = some (x,d)) (pos : 0 < n) :
    d.stream.length < c.stream.length := by
  obtain ⟨ok,eq⟩ := found (Nat.zero_lt_succ _) hit
  have charge := (fieldUse pos ok).one
  rw [eq,List.length_append];omega

theorem got {word : Bits} (pos : 0 < n) (ok : BoundedField n x word)
    (eq : c.stream = word++rest) :
    ∃ d, bound n c = some (x,d) ∧ d.stream = rest := by
  have seen := (getBound_exact pos c.stream x rest).mpr ⟨_,ok,eq⟩
  rw [← bound_eq] at seen
  obtain ⟨⟨v,d⟩,hit,last⟩ := Option.map_eq_some_iff.mp seen
  cases last;exact ⟨d,hit,rfl⟩

end RCompress.Zstd.FSE.Fields
